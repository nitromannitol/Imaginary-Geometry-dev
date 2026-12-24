import IGBlueprint.Lib.N11_4RokMid
import IGBlueprint.Lib.N11_4RgdScl
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N53_2FinTra

/-! # Node 11.4: the path and the shields have at most two points in common

`thin_of`: the path of the departure runs between the shields after its first point `0`, and so does the arc of the middle up to its last point. So the shields and the whole
path have at most two points in common, and no interval of the boundary goes to them (clause `thin` of `PlacedBy`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.R11w.Rdm
open IGBlueprint.Lib.N13_1Fin (btw_of_usable)

variable {J₀ J₁ : Junction} {k D₀ D₁ : ℝ} {p : Profile} {w : Walks} {u m : Curve} {d : ChordData} {y : Curve}

/-- The region between two shields misses them. -/
theorem shield_off {S : Shields} (hS : usable S) (t : Side) {q : Sph} (hq : q ∈ (redrawData k p S).region) : q ∉ (t.select S.1 S.2).trace := by
  obtain ⟨r, hr, rfl⟩ := hq
  have B := btw_of_usable hS
  have h0 : pt 0 ∉ half := N15_1.pt_notMem_half (by simp)
  have key : ∀ r' ∈ closure half, r' ∉ half → betweenChart S.1 S.2 r ≠ betweenChart S.1 S.2 r' := fun r' h1 h2 e =>
    h2 (B.emb.inj (subset_closure hr) h1 e ▸ hr)
  have z0 : pt 0 ∈ closure half := zero_mem_closure_half
  have z1 : pole ∈ closure half := pole_mem_closure_half
  have hray : ∀ s : Side, betweenChart S.1 S.2 r ∉ bank (betweenChart S.1 S.2) s := fun s ⟨r', ⟨x, hx, e1⟩, e2⟩ =>
    key r' (e1 ▸ N2_9.realPt_mem_closure_half x) (e1 ▸ N7_3Fin.realPt_not_half x) e2.symm
  show betweenChart S.1 S.2 r ∉ _
  intro hc
  have hends : (t.select S.1 S.2).start = pt 0 ∧ (t.select S.1 S.2).finish = pole ∧ bank (betweenChart S.1 S.2) t = (t.select S.1 S.2).openTrace := by
    cases t
    exacts [⟨hS.1.1, hS.1.2.1, B.left⟩, ⟨hS.2.1.1, hS.2.1.2.1, B.right⟩]
  rcases N9_3Fin.trace_split _ hc with h | h | h
  · exact hray t (hends.2.2 ▸ h)
  · exact key _ z0 h0 (h.trans (hends.1.trans B.zero.symm))
  · exact key _ z1 N1_1.pole_not_mem_half (h.trans (hends.2.1.trans B.emb.inf.symm))

/-- **The path meets the shields in at most two points.** -/
theorem path_shield (hS : usable (shields w)) (hdep : Departed J₀ (redrawData k p (shields w)) D₀ u d)
    (harc : (mcd J₀ D₀ D₁ w u d).Arc J₀ J₁ .redraw m) {t : Side} {q : Sph} (h1 : q ∈ ((zoomEnd J₀.e (-(h₀ J₀ D₀)) u).join m).trace)
    (h2 : q ∈ (flanks w t).trace) : q = pt 0 ∨ q = m.finish := by
  have hreg := (N11_4Rok.dep_facts hS hdep).1
  obtain ⟨-, -, dl, -, -, c, t', hc, -, ht, hst, -, hPt, -⟩ := hdep
  have B := btw_of_usable hS
  have hu : ∀ q ∈ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace, q ∈ (flanks w t).trace → q = pt 0 := fun q h1 h2 => by
    rw [hPt] at h1
    obtain ⟨r, ⟨s, hs, rfl⟩, rfl⟩ := h1
    rcases hs.1.eq_or_lt with e | h0
    · rw [← e]
      show betweenChart _ _ (c.segment t').start = pt 0
      rw [hst.start]; exact B.zero
    · exact absurd h2 (shield_off (k := k) (p := p) hS t (mem_image_of_mem _ (hst.sub ⟨s, ⟨h0, hs.2⟩, rfl⟩)))
  have ej : (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish = m.start := by rw [← dl]; exact harc.start.symm
  rw [N53_2Fin.trace_join_on ej] at h1
  rcases h1 with h1 | h1
  · exact Or.inl (hu q h1 h2)
  · rcases N9_3Fin.trace_split _ h1 with h | h | h
    · exact absurd h2 (shield_off (k := k) (p := p) hS t (hreg (harc.inside h)))
    · refine Or.inl (hu q ?_ h2)
      rw [h, ← ej]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · exact Or.inr h

attribute [local instance] CurveBorel.sphMetric in
/-- **The clause `thin`.** -/
theorem thin_of (hS : usable (shields w)) (hdep : Departed J₀ (redrawData k p (shields w)) D₀ u d)
    (harc : (mcd J₀ D₀ D₁ w u d).Arc J₀ J₁ .redraw m) (hg : (aft J₁ D₁ d y).good) (a b : ℝ) (hab : a < b) :
    ∃ v ∈ Ioo a b, (aft J₁ D₁ d y).f (realPt v) ∉ (acd J₀ J₁ D₀ D₁ w u m d y).P.trace ∨
      (aft J₁ D₁ d y).f (realPt v) ∉ ⋃ t, (flanks w t).trace := by
  by_contra hno
  push Not at hno
  set f := (aft J₁ D₁ d y).f with hf
  have h1 : ∀ v ∈ Ioo a b, f (realPt v) ∈ ({pt 0, m.finish} : Set Sph) := fun v hv => by
    obtain ⟨h1, h2⟩ := hno v hv
    obtain ⟨t, ht⟩ := mem_iUnion.1 h2
    exact path_shield hS hdep harc h1 ht
  have hc : ContinuousOn (fun v : ℝ => f (realPt v)) (Ioo a b) :=
    hg.2.1.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun v _ => N2_9.realPt_mem_closure_half v
  have hpre := isPreconnected_Ioo.image _ hc
  have hsub : ((fun v : ℝ => f (realPt v)) '' Ioo a b).Subsingleton :=
    ((Set.toFinite ({pt 0, m.finish} : Set Sph)).countable.isTotallyDisconnected) _ (image_subset_iff.2 h1) hpre
  obtain ⟨v, hv, hne⟩ := fibre_no_interval hg.2.1 hg.2.2 (f (realPt ((a + b) / 2))) (x₀ := (a + b) / 2) (ρ := (b - a) / 2) (by linarith)
  have e1 : (a + b) / 2 - (b - a) / 2 = a := by ring
  have e2 : (a + b) / 2 + (b - a) / 2 = b := by ring
  rw [e1, e2] at hv
  exact hne (hsub (mem_image_of_mem _ hv) (mem_image_of_mem _ ⟨by linarith, by linarith⟩))

end IGBlueprint.Lib.N11_4Rgd
