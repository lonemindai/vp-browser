module NC_TEST
(* VP-F1 (order 20261206-producer-vp-f1): non-vacuity tests and counterexamples.

   Part A (non-vacuity): the verified functions run on concrete inputs and give the
   expected answers, so the preconditions are satisfiable and the contracts are
   not met vacuously. "assert_norm" is checked by F*'s normalizer (it evaluates
   the program), "assert" by the SMT solver. FStar.Seq is an abstract type, so the
   normalizer cannot evaluate searches on sequences; for those, "assert" makes Z3
   unfold the recursive definition (F*'s fuel encoding of let rec), which is an
   evaluation of the code, not only of its contract.

   Part B (counterexamples): each deliberately false spec used in controls/ is
   shown false here on a concrete input, so its rejection by the verifier is the
   rejection of a FALSE statement, not a proof the solver merely failed to find. *)

open FStar.Seq
open BinarySearch
open MergeSort

(* ---------------- Part A: non-vacuity ---------------- *)

(* 0 2 4 6 8 10: sortedness proven by SMT, so bsearch's precondition is satisfiable. *)
let evens : s: seq int {BinarySearch.sorted s} = Seq.init 6 (fun (i: nat{i < 6}) -> 2 * i)

(* Searches on sequences, checked by Z3 (see header). *)
let _ = assert (bsearch evens 6 == Some 3)
let _ = assert (bsearch evens 7 == None)
let _ = assert (bsearch evens 0 == Some 0)
let _ = assert (bsearch evens 10 == Some 5)
let _ = assert (bsearch evens (-1) == None)
let _ = assert (bsearch evens 11 == None)
let _ = assert (bsearch (Seq.empty #int) 4 == None)

(* Sorts on lists, by evaluation (normalizer). *)

let _ = assert_norm (sort [3; 1; 2; 1] == [1; 1; 2; 3])
let _ = assert_norm (sort [] == [])
let _ = assert_norm (sort [5; 4; 3; 2; 1; 0; -1] == [-1; 0; 1; 2; 3; 4; 5])
let _ = assert_norm (sort [2; 7; 2; 7; 2] == [2; 2; 2; 7; 7])

(* ---------------- Part B: counterexamples to the false specs ---------------- *)

(* NC-BS-A claims bsearch returns the FIRST occurrence (i = 0 or s[i-1] < k).
   On 3 3 3 with key 3 it returns index 1, and s[0] = 3 is not < 3. *)
let threes : s: seq int {BinarySearch.sorted s} = Seq.create 3 3
let _ = assert (bsearch threes 3 == Some 0)
let _ = assert (Seq.index threes 0 == 3)

(* NC-BS-B drops the "sorted" precondition, i.e. claims found_or_absent for EVERY input.
   search_plain is search's body token for token with only the refinements removed
   (run_all.sh checks the two bodies are identical text after renaming), so
   search_plain s k 0 (length s) is what bsearch computes on any s. On the unsorted
   input 5 1 with key 5 it returns None although 5 is at index 0, and the
   claimed contract found_or_absent is FALSE for that result (last assert). *)
let rec search_plain (s: seq int) (k: int) (lo: nat) (hi: nat{lo <= hi /\ hi <= length s})
  : Tot (option nat) (decreases (hi - lo))
  = if lo = hi then None
    else begin
      let mid = lo + (hi - lo) / 2 in
      let v = index s mid in
      if v = k then Some mid
      else if v < k then search_plain s k (mid + 1) hi
      else search_plain s k lo mid
    end
let five_one : seq int = Seq.init 2 (fun (i: nat{i < 2}) -> if i = 0 then 5 else 1)
let _ = assert (search_plain five_one 5 0 2 == None)
let _ = assert (Seq.index five_one 0 == 5)
let _ = assert (~(BinarySearch.found_or_absent five_one 5 (search_plain five_one 5 0 (Seq.length five_one))))

(* NC-MS-A claims the output is STRICTLY increasing. sort [2; 2] = [2; 2] is not. *)
let _ = assert_norm (sort [2; 2] == [2; 2])

(* NC-MS-C claims the output is one element LONGER than the input. sort [3; 1] has
   length 2, the same as the input, not 2 + 1. *)
let _ = assert_norm (MergeSort.length (sort [3; 1]) == MergeSort.length [3; 1])
let _ = assert_norm (MergeSort.length (sort [3; 1]) <> MergeSort.length [3; 1] + 1)

(* NC-MS-B is a merge that drops the right element on a tie. With the true spec it is
   rejected; on [1] and [1] it returns [1], so count 1 is 1, not 1 + 1. *)
let rec merge_drop (l1 l2: list int) : Tot (list int) (decreases (MergeSort.length l1 + MergeSort.length l2)) =
  match l1, l2 with
  | [], _ -> l2
  | _, [] -> l1
  | x :: xs, y :: ys ->
    if x = y then x :: merge_drop xs ys
    else if x <= y then x :: merge_drop xs l2
    else y :: merge_drop l1 ys
let _ = assert_norm (merge_drop [1] [1] == [1])
