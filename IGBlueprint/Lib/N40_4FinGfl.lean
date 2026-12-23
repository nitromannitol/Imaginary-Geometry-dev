import IGBlueprint.Lib.N40_4FinArg
import IGBlueprint.Lib.N40_4FinGch
import IGBlueprint.Lib.N29_9FinMid
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 40.4: the field of a gap is the field of a lens in a pocket

`gap_field`: for a lens `m` between two rays and a based lens `l` of the lower ray, `m.field 0` is the field `l.field φ` read
in the pocket of `gap_chart`, up to the constant `φ σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N48_1Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident

variable {p : Seed} {θ ψ : ℝ} {a c : PlaneRay} {l m : Lens} {v : Pocket}

theorem turn_symm (hl : l.valid) {x y : ℂ} (hx : x ∈ closure H \ {0}) (hy : y ∈ closure H \ {0}) (h : x ≠ y) :
    l.turn x y = l.turn y x := (hl.2.2.2.2.2 x hx y hy h).2

/-- The two turns agree on the lower wall. -/
theorem turns_agree {A : Passage} (hA : A.I = univ) (hl : l.valid) (hm : m.valid)
    (hlc : l.agrees A .right) (hmc : m.agrees A .right) {φ : ℂ → ℂ} (hφi : InjOn φ (closure H \ {0}))
    (hr : ∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ φ x = y) (hw : ∀ x : ℝ, 0 < x → ∃ s, m.liftMap x = A.pos s)
    (he : ∀ x : ℝ, 0 < x → m.liftMap x = l.liftMap (φ x)) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (hmi : InjOn m.liftMap (closure H \ {0})) :
    m.turn x y = l.turn (φ x) (φ y) := by
  have key : ∀ {x y : ℝ} {s t : ℝ}, 0 < x → 0 < y → s < t → m.liftMap x = A.pos s → m.liftMap y = A.pos t →
      m.turn x y = l.turn (φ x) (φ y) := fun {x y s t} hx hy hst h1 h2 => by
    obtain ⟨x', hx', ex⟩ := hr x hx
    obtain ⟨y', hy', ey⟩ := hr y hy
    have e1 := hmc s (hA ▸ mem_univ s) t (hA ▸ mem_univ t) hst x (mem_ray.1.2 hx) y (mem_ray.1.2 hy) h1 h2
    have e2 := hlc s (hA ▸ mem_univ s) t (hA ▸ mem_univ t) hst x' (mem_ray.1.2 hx') y' (mem_ray.1.2 hy')
      (by rw [← ex, ← he x hx]; exact h1) (by rw [← ey, ← he y hy]; exact h2)
    rw [e1] at e2
    rw [ex, ey]
    linarith
  obtain ⟨s, hs⟩ := hw x hx
  obtain ⟨t, ht⟩ := hw y hy
  have hxm := real_mem hx.ne'
  have hym := real_mem hy.ne'
  have hne : (x : ℂ) ≠ y := fun e => hxy (Complex.ofReal_injective e)
  have hst : s ≠ t := fun e => hne (hmi hxm hym (by rw [hs, ht, e]))
  rcases lt_or_gt_of_ne hst with h | h
  · exact key hx hy h hs ht
  · obtain ⟨x', hx', ex⟩ := hr x hx
    obtain ⟨y', hy', ey⟩ := hr y hy
    rw [turn_symm hm hxm hym hne, key hy hx h ht hs]
    refine turn_symm hl ?_ ?_ fun e => hne (hφi hym hxm e).symm
    · rw [ey]; exact real_mem hy'.ne'
    · rw [ex]; exact real_mem hx'.ne'

/-- **The argument in the gap.** -/
theorem gap_argument (hP : Pair p θ ψ a c) (hl : l.based p θ a.sequence)
    (hm : m.incident (sheets p θ a.sequence 0) (sheets p ψ c.sequence 0))
    (hmc : m.agrees (sheets p θ a.sequence 0) .right)
    (hv : v.ofChord (l.transit p ψ c.sequence)) (hs : v.side = .right)
    (he : ∀ z ∈ closure H \ {0}, m.liftMap z = l.liftMap (localCoord v.chart z)) :
    ∀ z ∈ H, m.argument z = l.argument (localCoord v.chart z) + v.arg z := by
  have ea := sheet_zero hP.old p θ
  have ec := sheet_zero hP.new p ψ
  have hA : ProperLine (sheets p θ a.sequence 0).pos := ea ▸ hP.old.line
  have hC : ProperLine (sheets p ψ c.sequence 0).pos := ec ▸ hP.new.line
  obtain ⟨hL, -⟩ := exists_cellmap hP.old p θ hl.1
  obtain ⟨hM, τ, σ, W⟩ := exists_walls (l := m) hA hC hm.1 hm.2.2
  have B := pocket_maps (crossing_good hP hl.1) hv hs
  have hφi : InjOn (localCoord v.chart) (closure H \ {0}) := fun z hz w hw e => hM.inj hz hw (by rw [he z hz, he w hw, e])
  have hφH : MapsTo (localCoord v.chart) H H := fun z hz => (N9_8.dom_subset hv (B.bij.mapsTo hz)).1
  obtain ⟨Θm, Dm⟩ := lens_diag hm.1
  obtain ⟨Θl, Dl⟩ := lens_diag hl.1.1
  have h1 := arg_comp Dm Dl hm.1.2.2.2.2 hl.1.1.2.2.2.2 hL.diff B.diff B.cont B.maps hφH hφi
    (fun z hz => he z (H_sub hz)) hv.2.2.2.2.2.2.2.2.2.1
    (fun x hx => hv.2.2.2.2.2.2.2.2.2.2 x (hs ▸ mem_ray.1.2 hx))
    (fun x y hx hy hxy => turns_agree (sheet_line hP.old p θ 0).1 hl.1.1 hm.1 hl.2.1 hmc hφi
      (fun x hx => ⟨_, (B.right x hx).2.1, (B.right x hx).1⟩) (fun x hx => ⟨_, W.right x hx⟩)
      (fun x hx => he x (real_mem hx.ne')) hx hy hxy hM.inj)
  intro z hz
  rw [argument_eq rfl Dm hz, argument_eq rfl Dl (hφH hz)]
  exact h1 z hz

/-- **The field in the gap.** -/
theorem gap_field (hc : Clean a) (hP : Pair p θ ψ a c) (hl : l.based p θ a.sequence)
    (hm : m.incident (sheets p θ a.sequence 0) (sheets p ψ c.sequence 0))
    (hmc : m.agrees (sheets p θ a.sequence 0) .right)
    (hv : v.ofChord (l.transit p ψ c.sequence)) (hs : v.side = .right)
    (he : ∀ z ∈ closure H \ {0}, m.liftMap z = l.liftMap (localCoord v.chart z)) (φ : ℝ) (f : PlaneField) :
    m.field p 0 f = shift (v.inPocket p.q (l.field p φ f)) (-(φ * p.σ)) := by
  have B := pocket_maps (crossing_good hP hl.1) hv hs
  have harg := gap_argument hP hl hm hmc hv hs he
  have hφH : MapsTo (localCoord v.chart) H H := fun z hz => (N9_8.dom_subset hv (B.bij.mapsTo hz)).1
  obtain ⟨hd, hb, -, -⟩ := hc.chart hl.1
  have hU : MapsTo l.project (points hWin) (points (⊤ : Window)) := fun _ _ => by rw [N29_1.points_top]; trivial
  have hvc : ContinuousOn v.arg H := hv.2.2.2.2.2.2.2.2.2.1.1
  have hcomp : v.inPocket p.q (l.field p φ f) = pullAdd hWin (l.project ∘ localCoord v.chart)
      (fun z => corr p l φ (localCoord v.chart z) + -chi p.q * v.arg z) f :=
    N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) hd hb.injOn hU (corr_cont hc.fine hl.1 φ) B.diff
      B.bij.injOn hφH (continuousOn_const.mul hvc) f
  have hdc := hd.comp B.diff hφH
  have hic : InjOn (l.project ∘ localCoord v.chart) H := hb.injOn.comp B.bij.injOn hφH
  have hUc : MapsTo (l.project ∘ localCoord v.chart) (points hWin) (points (⊤ : Window)) := fun _ _ => by
    rw [N29_1.points_top]; trivial
  have hcc : ContinuousOn (fun z => corr p l φ (localCoord v.chart z) + -chi p.q * v.arg z) H :=
    ((corr_cont hc.fine hl.1 φ).comp B.diff.continuousOn hφH).add (continuousOn_const.mul hvc)
  have h0 : shift f 0 = f := N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring
  have h1 := N21_2Fin.pullAdd_shift (U := ⊤) (V := hWin) hdc hic hUc hcc 0 (φ * p.σ) (g' := corr p m 0)
    (fun z hz => by
      have hz : z ∈ H := hz
      show _ = _ - _
      unfold corr
      rw [harg z hz, he z (H_sub hz), show p.σ = chi p.q from rfl]; ring) f
  rw [h0, zero_sub, ← hcomp] at h1
  rw [← h1]
  exact Lib.N14_1.pullAdd_congrOn (fun z hz => by
    have hz : z ∈ H := hz
    show Complex.exp (m.liftMap z) = Complex.exp (l.liftMap (localCoord v.chart z))
    rw [he z (H_sub hz)]) (fun _ _ => rfl) f

end IGBlueprint.Lib.N40_4Fin
