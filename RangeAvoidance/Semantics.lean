/-
Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
Author: Benjamin Stanley Frohman
-/
import RangeAvoidance.Reduction

/-!
# RangeAvoidance.Semantics

Semantics lock (Truth Gate) for Section 1 of `paper/RangeAvoidanceSurvey.tex`.

STATUS: DRAFT. `paper_claim` below is a proposed transcription; it has not been approved by the
author, so no lock is in force (`truth-gate.lock.json` records `"approved": false`).
-/

namespace RangeAvoidance.Semantics

open RangeAvoidanceReduction

/-- What the Lean development proves (statement of `S2E_circuit_lower_bound`). -/
def formal_claim : Prop :=
  ∀ solver : AvoidSolver, ∀ n : ℕ, 16 ≤ n →
    ∃ m : ℕ, m < 2 ^ n ∧ ∃ decode : Str m → Circuit n (paperSize n),
      Function.Surjective decode ∧
      Set.range (TTGen n m decode) = Set.range (truthTable (n := n) (s := paperSize n)) ∧
      ∀ C : Circuit n (paperSize n), truthTable C ≠ solver.A (TTGen n m decode)

/-- Paper statement, transcribed directly from the English (finite model; uniformity, the size of
`G_n`, `FS₂P` and `S₂E` are not modelled).

Source: `paper/RangeAvoidanceSurvey.tex`,
sha256 `b8434ac0a2550064470fe2d2c19c96d15b31bd49aa110f83b4d3ab5b64410ebf`, Section 1, items 1–2:

> "For each sufficiently large \(n\) let \(N=2^n\) and \(s=\lfloor 2^n/(2n)\rfloor\). There exists a
> circuit \(G_n:\{0,1\}^m\to\{0,1\}^N\) of size \(\mathrm{poly}(N)\) that maps encodings of size-\(s\)
> circuits to their truth tables, and the encoding length satisfies \(m=O(s\log s)<N\)."
>
> "Since \(m<N\), \(G_n\) is not surjective. The single-valued algorithm returns a unique string
> \(y=A(G_n)\notin\mathrm{Range}(G_n)\). By construction, \(y\) is the truth table of a function
> that cannot be computed by any circuit of size \(s=\Omega(2^n/n)\)." -/
def paper_claim : Prop :=
  ∀ A : AvoidSolver, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ m : ℕ, m < 2 ^ n ∧ ∃ G : Str m → Str (2 ^ n),
      (∀ y : Str (2 ^ n), y ∈ Set.range G ↔
        ∃ C : Circuit n (2 ^ n / (2 * n)), y = fun i => eval C (inputEquiv n i)) ∧
      A.A G ∉ Set.range G ∧
      ¬ ∃ C : Circuit n (2 ^ n / (2 * n)), ∀ x : Str n, eval C x = A.A G ((inputEquiv n).symm x)

theorem formal_claim_holds : formal_claim := fun solver n hn =>
  S2E_circuit_lower_bound solver n hn

theorem paper_of_formal (h : formal_claim) : paper_claim := by
  intro A
  refine ⟨16, fun n hn => ?_⟩
  obtain ⟨m, hm, decode, _hsurj, hrange, hno⟩ := h A n hn
  refine ⟨m, hm, TTGen n m decode, ?_, A.correct _ hm, ?_⟩
  · intro y
    rw [hrange]
    constructor
    · rintro ⟨C, rfl⟩; exact ⟨C, rfl⟩
    · rintro ⟨C, rfl⟩; exact ⟨C, rfl⟩
  · rintro ⟨C, hC⟩
    apply hno C
    funext i
    show eval C (inputEquiv n i) = _
    rw [hC, Equiv.symm_apply_apply]

/-- `formal_claim ↔ paper_claim`. Forward: `paper_of_formal`. Backward: the formal claim is a
theorem (`S2E_circuit_lower_bound`); the paper's "sufficiently large" threshold is `n₀ = 16`. -/
theorem intended_correspondence : formal_claim ↔ paper_claim :=
  ⟨paper_of_formal, fun _ => formal_claim_holds⟩

end RangeAvoidance.Semantics
