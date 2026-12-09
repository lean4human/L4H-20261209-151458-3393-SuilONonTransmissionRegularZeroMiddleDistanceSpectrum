-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.Refutation

open scoped BigOperators

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  first
  | exact D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.result
  | intro classify
    apply D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.result
    intro V _ _ G connected spectrum_eq
    rintro ⟨x, y, different⟩
    refine classify V G connected spectrum_eq ⟨x, y, ?_⟩
    intro equal
    change (∑ z : V, (G.dist x z : ℝ)) = (∑ z : V, (G.dist y z : ℝ)) at equal
    apply different
    change (∑ z : V, G.dist x z) = (∑ z : V, G.dist y z)
    exact_mod_cast equal
