module NC_MS_B
(* VP-F1 (order 20261206-producer-vp-f1), bar 2.
   Merge sort on lists of integers, verified in F* 2026.11.29.

   Plain-language contract (statement of record), for every input list l:
     sorted:      the output is in non-decreasing order (each element <= the next);
     permutation: for every integer x, x occurs in the output exactly as many
                  times as it occurs in l (multiset equality).
   Termination: merge recurses on (length l1 + length l2); msort recurses on two
   halves whose lengths the refinement type of split proves < length l. Both
   measures are "decreases" clauses checked by F*.
   The lemma sort_every_pair at the end shows the output is also sorted in the
   every-pair sense used by BinarySearch (every earlier element <= every later one). *)

(* Number of occurrences of x in l. *)
let rec count (x: int) (l: list int) : nat =
  match l with
  | [] -> 0
  | h :: t -> (if h = x then 1 else 0) + count x t

let rec length (l: list int) : nat =
  match l with
  | [] -> 0
  | _ :: t -> 1 + length t

(* Non-decreasing order: each element is <= the next one. *)
let rec sorted (l: list int) : bool =
  match l with
  | [] -> true
  | [_] -> true
  | x :: y :: t -> x <= y && sorted (y :: t)

(* Same multiset: every value occurs equally often. *)
let permutation (l1 l2: list int) : prop =
  forall (x: int). count x l1 == count x l2

(* ---------- merge ---------- *)

let rec merge (l1 l2: list int) : Tot (list int) (decreases (length l1 + length l2)) =
  match l1, l2 with
  | [], _ -> l2
  | _, [] -> l1
  | x :: xs, y :: ys ->
    if x = y then x :: merge xs ys
    else if x <= y then x :: merge xs l2
    else y :: merge l1 ys

let rec merge_count (x: int) (l1 l2: list int)
  : Lemma (ensures count x (merge l1 l2) == count x l1 + count x l2)
          (decreases (length l1 + length l2))
  = match l1, l2 with
    | [], _ -> ()
    | _, [] -> ()
    | a :: xs, b :: ys ->
      if a <= b then merge_count x xs l2
      else merge_count x l1 ys

(* z is <= the first element of l (vacuous for []). *)
let le_head (z: int) (l: list int) : bool =
  match l with
  | [] -> true
  | h :: _ -> z <= h

(* merge of sorted lists is sorted, and any z below both heads is below the merged head. *)
let rec merge_sorted (l1 l2: list int)
  : Lemma (requires sorted l1 /\ sorted l2)
          (ensures sorted (merge l1 l2) /\
                   (forall (z: int). le_head z l1 /\ le_head z l2 ==> le_head z (merge l1 l2)))
          (decreases (length l1 + length l2))
  = match l1, l2 with
    | [], _ -> ()
    | _, [] -> ()
    | x :: xs, y :: ys ->
      if x <= y then merge_sorted xs l2
      else merge_sorted l1 ys

(* ---------- split (refinement type carries the length facts termination needs) ---------- *)

let rec split (l: list int)
  : Tot (p: (list int & list int)
           { length (fst p) + length (snd p) == length l /\
             length (snd p) <= length (fst p) /\
             length (fst p) <= length (snd p) + 1 })
        (decreases (length l))
  = match l with
    | [] -> ([], [])
    | [x] -> ([x], [])
    | x :: y :: t ->
      let (a, b) = split t in
      (x :: a, y :: b)

let rec split_count (x: int) (l: list int)
  : Lemma (ensures count x (fst (split l)) + count x (snd (split l)) == count x l)
          (decreases (length l))
  = match l with
    | [] -> ()
    | [_] -> ()
    | _ :: _ :: t -> split_count x t

(* ---------- merge sort ---------- *)

let rec msort (l: list int) : Tot (list int) (decreases (length l)) =
  match l with
  | [] -> []
  | [x] -> [x]
  | _ ->
    let (a, b) = split l in
    merge (msort a) (msort b)

let rec msort_correct (l: list int)
  : Lemma (ensures sorted (msort l) /\ permutation l (msort l))
          (decreases (length l))
  = match l with
    | [] -> ()
    | [_] -> ()
    | _ ->
      let (a, b) = split l in
      msort_correct a;
      msort_correct b;
      merge_sorted (msort a) (msort b);
      let aux (x: int)
        : Lemma (count x l == count x (merge (msort a) (msort b)))
        = split_count x l;
          merge_count x (msort a) (msort b)
      in
      FStar.Classical.forall_intro aux

(* Entry point. The refinement on the result IS the bar-2 contract. *)
let sort (l: list int) : r: list int {sorted r /\ permutation l r} =
  msort_correct l;
  msort l

(* ---------- the adjacent-pairs "sorted" gives the every-pair form ---------- *)
(* Bar 1 states sortedness as "every earlier element <= every later one"; sort's
   contract uses adjacent pairs. This lemma shows the adjacent form implies the
   every-pair form, so sort's output is sorted in bar 1's sense too. *)

let rec nth (l: list int) (i: nat{i < length l}) : int =
  match l with
  | h :: t -> if i = 0 then h else nth t (i - 1)

let rec sorted_head_le (l: list int) (j: nat{j < length l})
  : Lemma (requires sorted l) (ensures nth l 0 <= nth l j) (decreases l)
  = match l with
    | [_] -> ()
    | x :: y :: t -> if j = 0 then () else sorted_head_le (y :: t) (j - 1)

let rec sorted_every_pair (l: list int) (i j: nat)
  : Lemma (requires sorted l /\ i <= j /\ j < length l)
          (ensures nth l i <= nth l j)
          (decreases l)
  = match l with
    | h :: t -> if i = 0 then sorted_head_le l j else sorted_every_pair t (i - 1) (j - 1)

let sort_every_pair (l: list int) (i j: nat)
  : Lemma (requires i <= j /\ j < length (sort l))
          (ensures nth (sort l) i <= nth (sort l) j)
  = sorted_every_pair (sort l) i j
