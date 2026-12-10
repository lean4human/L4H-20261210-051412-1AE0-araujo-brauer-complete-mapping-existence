-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.PerfectMatchings.AraujoBrauerCompleteMapping

open D5.S0.Certificates.AraujoOrthodoxCompleteMappingRefutation (CompleteMapping)

private theorem diagramCompleteMapping_iff {n : ℕ} {allowed : Setoid (Bool × Fin n) → Prop}
    (M : Monoid (Subtype allowed))
    (hmul : ∀ a b : Subtype allowed,
      (M.mul a b).val = BrauerMappingProblem.partitionProduct a.val b.val) :
    BrauerMappingProblem.HasCompleteMapping allowed ↔
      ∃ α : Subtype allowed → Subtype allowed,
        @CompleteMapping (Subtype allowed) M.toSemigroup α := by
  constructor
  · rintro ⟨α, θ, hα, hθ, hproduct⟩
    have heq : (fun x : Subtype allowed => M.mul x (α x)) = θ :=
      funext fun x => Subtype.ext ((hmul x (α x)).trans (hproduct x).symm)
    refine ⟨α, ?_⟩
    change Function.Bijective α ∧ Function.Bijective (fun x => M.mul x (α x))
    exact ⟨hα, by simpa only [heq] using hθ⟩
  · rintro ⟨α, hα⟩
    change Function.Bijective α ∧ Function.Bijective (fun x => M.mul x (α x)) at hα
    exact ⟨α, (fun x => M.mul x (α x)), hα.1, hα.2, fun x => hmul x (α x)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨⟨B, _⟩, ⟨PB, _⟩, hB, hPB⟩ :=
    D5.S3.Combinatorics.PerfectMatchings.AraujoBrauerCompleteMapping.result n hn
  exact
    ⟨(diagramCompleteMapping_iff (allowed := BrauerMappingProblem.IsBrauer (n := n))
        B.algebra B.multiplication).trans (hB B),
     (diagramCompleteMapping_iff (allowed := BrauerMappingProblem.IsPartialBrauer (n := n))
        PB.algebra PB.multiplication).trans (hPB PB)⟩
