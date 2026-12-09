import Mathlib

/-- The real matrix of shortest-path distances. -/
noncomputable def SuilODistanceClassification.distanceMatrix {V : Type}
    (G : SimpleGraph V) : Matrix V V ℝ :=
  fun x y => (G.dist x y : ℝ)

/-- The sum of the distances from a vertex to all vertices. -/
noncomputable def SuilODistanceClassification.transmission {V : Type} [Fintype V]
    (G : SimpleGraph V) (x : V) : ℝ :=
  Finset.univ.sum fun y => SuilODistanceClassification.distanceMatrix G x y

noncomputable def SuilODistanceClassification.seidelSwitch {V : Type}
    (G : SimpleGraph V) (part : V → Prop) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y =>
    letI : Decidable (part x ↔ part y) := Classical.propDecidable (part x ↔ part y)
    if part x ↔ part y then G.Adj x y else ¬ G.Adj x y

def SuilODistanceClassification.gridGraph : SimpleGraph (Fin 6 × Fin 6) :=
  SimpleGraph.fromRel fun x y => x.1 = y.1 ∨ x.2 = y.2

abbrev SuilODistanceClassification.TriangleVertex := {p : Fin 11 × Fin 11 // p.1 < p.2}

def SuilODistanceClassification.triangularGraph :
    SimpleGraph SuilODistanceClassification.TriangleVertex :=
  SimpleGraph.fromRel fun x y =>
    x.val.1 = y.val.1 ∨ x.val.1 = y.val.2 ∨ x.val.2 = y.val.1 ∨ x.val.2 = y.val.2

noncomputable def SuilODistanceClassification.graph36 : SimpleGraph (Fin 6 × Fin 6) :=
  SuilODistanceClassification.seidelSwitch SuilODistanceClassification.gridGraph fun x => x.2 = 0

noncomputable def SuilODistanceClassification.graph55 :
    SimpleGraph SuilODistanceClassification.TriangleVertex :=
  SuilODistanceClassification.seidelSwitch SuilODistanceClassification.triangularGraph fun x =>
    x.val.1 = 0 ∨ x.val.2 = 0

/-- The proposed classification in Section 4 of arXiv:2611.00126v1. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected →
    (∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      spectrum ℝ (SuilODistanceClassification.distanceMatrix G) = {0, a, b}) →
    (∃ x y : V,
      SuilODistanceClassification.transmission G x ≠
        SuilODistanceClassification.transmission G y) →
    Nonempty (G ≃g SuilODistanceClassification.graph36) ∨
      Nonempty (G ≃g SuilODistanceClassification.graph55)
