import MoT.S12R1Def

/-!
# Word for 12-R4: a set covered by small arcs with summable shadows

`Covered S`: there are countably many charts with summable shadows (12-R1) such that each point of `S` lies on the arcs of charts of this
family whose image is as small as one likes. Nothing is asked about how the rest of `S` meets such an arc.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace MoT.S12R4

/-- The data of a chart: the interval `[a, b]`, the neighbourhood `N`, the map `F`. -/
abbrev Cht := ℝ × ℝ × Set ℂ × (ℂ → ℂ)

/-- The data are a chart with summable shadows. -/
def Cht.Good (i : Cht) : Prop := S12R1.IsShadowChart i.1 i.2.1 i.2.2.1 i.2.2.2

/-- The arc of a chart. -/
def Cht.arc (i : Cht) : Set ℂ := i.2.2.2 '' S12R1.base i.1 i.2.1

/-- The part of the plane which a chart uses. -/
def Cht.image (i : Cht) : Set ℂ := i.2.2.2 '' (i.2.2.1 ∩ {z | 0 < z.im} ∪ S12R1.base i.1 i.2.1)

/-- `S` is covered by countably many arcs with summable shadows, arbitrarily small ones around each point. -/
def Covered (S : Set ℂ) : Prop :=
  ∃ I : Set Cht, I.Countable ∧ (∀ i ∈ I, i.Good) ∧ ∀ p ∈ S, ∀ V ∈ 𝓝 p, ∃ i ∈ I, p ∈ i.arc ∧ i.image ⊆ V

end MoT.S12R4
