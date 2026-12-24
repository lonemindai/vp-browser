module NC_BS_A
(* VP-F1 (order 20261206-producer-vp-f1), bar 1.
   Binary search over a sorted sequence of integers, verified in F* 2026.11.29.

   Plain-language contract (statement of record):
     input:  a sequence s of integers sorted in non-decreasing order, and a key k;
     output: Some i  => i is a valid index of s and s[i] = k;
             None    => no index of s holds k (k is absent from s).
   Termination: the recursion is on the half-open window [lo, hi) and the
   measure (hi - lo) strictly decreases on every recursive call ("decreases"
   clause below, discharged by F*'s termination checker). *)

open FStar.Seq

(* s is sorted in non-decreasing order: every earlier element is <= every later one. *)
let sorted (s: seq int) : prop =
  forall (i j: nat). i <= j /\ j < length s ==> index s i <= index s j

(* The found / not-found contract of bar 1. *)
let found_or_absent (s: seq int) (k: int) (r: option nat) : prop =
  match r with
  | Some i -> i < length s /\ index s i == k /\ (i == 0 \/ index s (i - 1) < k)
  | None   -> forall (i: nat). i < length s ==> ~(index s i == k)

(* Loop invariant: everything left of lo is < k, everything from hi on is > k. *)
let rec search (s: seq int{sorted s}) (k: int)
               (lo: nat) (hi: nat{lo <= hi /\ hi <= length s})
  : Pure (option nat)
    (requires (forall (i: nat). i < lo ==> index s i < k) /\
              (forall (i: nat). hi <= i /\ i < length s ==> index s i > k))
    (ensures  (fun r -> found_or_absent s k r))
    (decreases (hi - lo))
  = if lo = hi then None
    else begin
      let mid = lo + (hi - lo) / 2 in
      let v = index s mid in
      if v = k then Some mid
      else if v < k then search s k (mid + 1) hi
      else search s k lo mid
    end

(* Entry point. The refinement on the result IS the bar-1 contract. *)
let bsearch (s: seq int{sorted s}) (k: int) : r: option nat {found_or_absent s k r} =
  search s k 0 (length s)
