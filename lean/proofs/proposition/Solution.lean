-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import all D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.Refutation

open scoped BigOperators
open D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum (seidelSwitch graph36 graph55)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro classify
  apply D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.result
  intro V _ _ G connected spectrum_eq
  rintro ⟨x, y, different⟩
  have differentReal : SuilODistanceClassification.transmission G x ≠
      SuilODistanceClassification.transmission G y := by
    intro equal
    apply different
    change (∑ z : V, (G.dist x z : ℝ)) = (∑ z : V, (G.dist y z : ℝ)) at equal ⊢
    exact equal
  have classified := classify V G connected spectrum_eq ⟨x, y, differentReal⟩
  have switch_eq {W : Type} (H : SimpleGraph W) (part : W → Prop) :
      SuilODistanceClassification.seidelSwitch H part = seidelSwitch H part := by
    unfold SuilODistanceClassification.seidelSwitch seidelSwitch
    apply congrArg (fun r : W → W → Prop => SimpleGraph.fromRel r)
    funext u v
    by_cases samePart : part u ↔ part v <;> simp [samePart]
  have graph36_eq : SuilODistanceClassification.graph36 = graph36 := by
    unfold SuilODistanceClassification.graph36 graph36
    exact switch_eq _ _
  have graph55_eq : SuilODistanceClassification.graph55 = graph55 := by
    unfold SuilODistanceClassification.graph55 graph55
    exact switch_eq _ _
  simpa only [graph36_eq, graph55_eq] using classified
