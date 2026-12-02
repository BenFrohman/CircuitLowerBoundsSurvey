/-
Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
Author: Benjamin Stanley Frohman
-/
import RangeAvoidance.Reduction

/-!
# RangeAvoidance.Semantics

Semantics lock (Truth Gate) for Section 2 ("Lean 4 model of Section 1") of the paper, version 1.0.1:

* `paper/RangeAvoidanceSurvey.tex`, sha256
  `aadc4cd9b3ca1c7efbdc0b48ac5b00a32b2d19fe244bbef7bff10a5622b6a738`;
* `paper/RangeAvoidanceSurvey.pdf`, sha256
  `a5bb16383e414523aca647f57313c09ca8c795e14762ed583c403291392705c2`.

STATUS: APPROVED by Benjamin Stanley Frohman (chat 2026-12-02 03:15 CT: "Yes approve for your
entire plan"); see `truth-gate.lock.json`. `paper_claim` is written from the English of the two
items of Section 2, using only the model notions the paper defines there (circuits of size `s` on
`n` inputs, strings `Fin m → Bool`, Avoid solvers); it never mentions `formal_claim`. Section 1 is
cited exposition and is not locked: the size `poly(N)` of `G_n`, the bound `m = O(s log s)` and
membership in `S₂E` are not formalized, and the paper says so.
-/

namespace RangeAvoidance.Semantics

open RangeAvoidanceReduction SuccinctRangeAvoidance

/-- What the Lean development proves: the statements of `S2E_circuit_lower_bound`,
`poly_encoding_exists` and `NP_circuit_lower_bound_from_succinct_avoid`. -/
def formal_claim : Prop :=
  (∀ solver : AvoidSolver, ∀ n : ℕ, 16 ≤ n →
    ∃ m : ℕ, m < 2 ^ n ∧ ∃ decode : Str m → Circuit n (paperSize n),
      Function.Surjective decode ∧
      Set.range (TTGen n m decode) = Set.range (truthTable (n := n) (s := paperSize n)) ∧
      ∀ C : Circuit n (paperSize n), truthTable C ≠ solver.A (TTGen n m decode)) ∧
  (∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ m : ℕ, m < 2 ^ n ∧ ∃ encode : Circuit n (n ^ k) → Str m, Function.Injective encode) ∧
  (∀ solver : SuccinctAvoidSolver, ∀ k : ℕ,
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ m : ℕ, m < 2 ^ n ∧ ∃ decode : Str m → Circuit n (n ^ k),
      Function.Surjective decode ∧
      ¬ ∃ C : Circuit n (n ^ k), ∀ x : Str n,
          eval C x = solver.A (succinctTTGen n m decode) ((inputEquiv n).symm x))

/-- Paper statement, transcribed directly from the English of Section 2. Truth tables are written
out as `i ↦ eval C (inputEquiv n i)`, and `G_n` as `e ↦ truth table of the decoded circuit`.

Source: `paper/RangeAvoidanceSurvey.tex` (version 1.0.1),
sha256 `aadc4cd9b3ca1c7efbdc0b48ac5b00a32b2d19fe244bbef7bff10a5622b6a738`, Section 2:

> "for every Avoid solver \(A\) and every \(n\ge 16\), with \(s=\lfloor 2^n/(2n)\rfloor\), there are an
> \(m<2^n\) (the proof takes \(m=2(n-2)s\)) and a surjective decoding of \(\{0,1\}^m\) onto the
> size-\(s\) circuits whose truth-table generator \(G_n\) has range exactly the truth tables of
> size-\(s\) circuits, and \(A(G_n)\) is the truth table of no size-\(s\) circuit"
>
> "for each \(k\), circuits of size \(n^k\) inject into fewer than \(2^n\) bits for all large \(n\);
> and for every succinct Avoid solver and each \(k\), for all large \(n\) there are an \(m<2^n\)
> and a surjective decoding of \(\{0,1\}^m\) onto the circuits of size \(n^k\) such that the
> solver's output on the succinct generator is the truth table of no circuit of size \(n^k\)" -/
def paper_claim : Prop :=
  (∀ A : AvoidSolver, ∀ n : ℕ, 16 ≤ n →
    ∃ m : ℕ, m < 2 ^ n ∧ ∃ dec : Str m → Circuit n (2 ^ n / (2 * n)),
      Function.Surjective dec ∧
      (∀ y : Str (2 ^ n),
        (∃ e : Str m, (fun i => eval (dec e) (inputEquiv n i)) = y) ↔
          ∃ C : Circuit n (2 ^ n / (2 * n)), (fun i => eval C (inputEquiv n i)) = y) ∧
      ¬ ∃ C : Circuit n (2 ^ n / (2 * n)),
          (fun i => eval C (inputEquiv n i)) =
            A.A (fun (e : Str m) (i : Fin (2 ^ n)) => eval (dec e) (inputEquiv n i))) ∧
  (∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ m : ℕ, m < 2 ^ n ∧ ∃ enc : Circuit n (n ^ k) → Str m, Function.Injective enc) ∧
  (∀ A : SuccinctAvoidSolver, ∀ k : ℕ,
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ m : ℕ, m < 2 ^ n ∧ ∃ dec : Str m → Circuit n (n ^ k),
      Function.Surjective dec ∧
      ¬ ∃ C : Circuit n (n ^ k), ∀ x : Str n,
          eval C x = A.A (fun (e : Str m) (x : Str n) => eval (dec e) x) ((inputEquiv n).symm x))

theorem formal_claim_holds : formal_claim :=
  ⟨fun solver n hn => S2E_circuit_lower_bound solver n hn, poly_encoding_exists,
    fun solver k => NP_circuit_lower_bound_from_succinct_avoid solver k⟩

theorem paper_of_formal (h : formal_claim) : paper_claim := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun A n hn => ?_, h2, fun A k => h3 A k⟩
  obtain ⟨m, hm, dec, hsurj, _hrange, hno⟩ := h1 A n hn
  refine ⟨m, hm, dec, hsurj, fun y => ?_, ?_⟩
  · constructor
    · rintro ⟨e, rfl⟩
      exact ⟨dec e, rfl⟩
    · rintro ⟨C, rfl⟩
      obtain ⟨e, he⟩ := hsurj C
      subst he
      exact ⟨e, rfl⟩
  · rintro ⟨C, hC⟩
    exact hno C hC

theorem formal_of_paper (h : paper_claim) : formal_claim := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun A n hn => ?_, h2, fun A k => h3 A k⟩
  obtain ⟨m, hm, dec, hsurj, hrange, hno⟩ := h1 A n hn
  refine ⟨m, hm, dec, hsurj, ?_, fun C hC => hno ⟨C, hC⟩⟩
  ext y
  exact hrange y

/-- `formal_claim ↔ paper_claim`, by `paper_of_formal` and `formal_of_paper`. -/
theorem intended_correspondence : formal_claim ↔ paper_claim :=
  ⟨paper_of_formal, formal_of_paper⟩

theorem paper_claim_holds : paper_claim := paper_of_formal formal_claim_holds

end RangeAvoidance.Semantics
