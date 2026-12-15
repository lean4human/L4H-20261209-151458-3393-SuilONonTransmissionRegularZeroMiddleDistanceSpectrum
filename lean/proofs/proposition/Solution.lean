-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.Refutation

open scoped BigOperators

open scoped Classical in
private theorem transferSeidelSwitchIso {V W : Type} {G : SimpleGraph V}
    (H : SimpleGraph W) (part : W → Prop)
    (classified : Nonempty (G ≃g SuilODistanceClassification.seidelSwitch H part)) :
    Nonempty (G ≃g SimpleGraph.fromRel (fun u v =>
      if part u ↔ part v then H.Adj u v else ¬ H.Adj u v)) := by
  have switch_eq : SuilODistanceClassification.seidelSwitch H part =
      SimpleGraph.fromRel (fun u v =>
        if part u ↔ part v then H.Adj u v else ¬ H.Adj u v) := by
    unfold SuilODistanceClassification.seidelSwitch
    apply congrArg (fun r : W → W → Prop => SimpleGraph.fromRel r)
    funext u v
    by_cases samePart : part u ↔ part v <;> simp [samePart]
  simpa only [switch_eq] using classified

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro classify
  apply D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.result
  unfold D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.claim
  intro V _ _ G connected spectrum_eq
  rintro ⟨x, y, different⟩
  have differentReal : SuilODistanceClassification.transmission G x ≠
      SuilODistanceClassification.transmission G y := by
    intro equal
    apply different
    change (∑ z : V, (G.dist x z : ℝ)) = (∑ z : V, (G.dist y z : ℝ)) at equal ⊢
    exact equal
  rcases classify V G connected spectrum_eq ⟨x, y, differentReal⟩ with h36 | h55
  · exact Or.inl (transferSeidelSwitchIso SuilODistanceClassification.gridGraph
      (fun x => x.2 = 0) h36)
  · exact Or.inr (transferSeidelSwitchIso SuilODistanceClassification.triangularGraph
      (fun x => x.val.1 = 0 ∨ x.val.2 = 0) h55)
