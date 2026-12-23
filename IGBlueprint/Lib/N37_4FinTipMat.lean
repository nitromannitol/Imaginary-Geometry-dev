import IGBlueprint.Lib.N37_4FinTipPtu
import IGBlueprint.Lib.N37_4FinTipInl
import IGBlueprint.Lib.N40_4FinOwn
import IGBlueprint.Lib.N14_1LiftAgreement
import IGBlueprint.Lib.N43_1FinFut
import IGBlueprint.Lib.N29_5FinLog
import IGBlueprint.Lib.N29_7FinGrad

/-!
# Node 37.4: the field of the partner chord after the stop is the field of the view

`exists_brs`: branches exist. `active_read`: the active field of the partner in the nest `N₁` is the field `h` in the chart after unzipping, up to a
constant. `local_read`: the field of the view in the inlay `τ` is the field `h` in the same chart, up to a constant. `field_match`: hence the two
are equal, if both have their additive constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (kcap)
open IGBlueprint.Lib.N28_2P2 (Inlay launchOf)

variable {p : Seed} {χ g Λ : ℂ → ℂ} {α γ : ℂ → ℝ} {U C B : Window}

/-- **Branches exist.** -/
theorem exists_brs (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H) (h0 : ∀ z ∈ H, χ z ≠ 0) : ∃ Λ α, Brs χ Λ α := by
  have hne : (H : Set ℂ).Nonempty := ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩
  have hdd := hd.deriv QuantumZipper.isOpen_H
  obtain ⟨Λ, h1, h2⟩ := N29_5Fin.exists_log_convex N27_1Fin.convex_H QuantumZipper.isOpen_H hne hd.continuousOn h0
  obtain ⟨Λ', h3, h4⟩ := N29_5Fin.exists_log_convex N27_1Fin.convex_H QuantumZipper.isOpen_H hne hdd.continuousOn
    (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hd hi hz)
  exact ⟨Λ, fun z => (Λ' z).im, N29_7Fin.holo_of_cont_log hd h1 h2, h2, Complex.continuous_im.comp_continuousOn h3, fun z hz => N27_1Fin.argOf_im (h4 z hz)⟩

/-- Branches of a composition. -/
theorem Brs.comp (hb : Brs χ Λ α) (hd : DifferentiableOn ℂ χ H) (hg : DifferentiableOn ℂ g H) (hm : MapsTo g H H) (hl : Lift H g γ) :
    Brs (χ ∘ g) (Λ ∘ g) fun z => α (g z) + γ z :=
  ⟨hb.log.comp hg hm, fun z hz => hb.exp _ (hm hz), N14_1.lift_comp_on QuantumZipper.isOpen_H QuantumZipper.isOpen_H hd hg hm hb.lift hl⟩

/-- Fields in a chart after a change of coordinates. -/
theorem pull_shift {A A' : Window} (hA' : points A' ⊆ H) (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H) (hU : MapsTo χ (points A') (points U))
    {b c : ℂ → ℝ} (hb : ContinuousOn b (points A')) (hdg : DifferentiableOn ℂ g (points A)) (hig : InjOn g (points A))
    (hg : MapsTo g (points A) (points A')) (hc : ContinuousOn c (points A)) (κ : ℝ) (h : Fld U) :
    pullAdd A g c (shift (pullAdd A' χ b h) κ) = shift (pullAdd A (χ ∘ g) (fun z => b (g z) + c z) h) κ := by
  have h1 : shift (pullAdd A' χ b h) κ = pullAdd A' χ (fun z => b z + κ) h :=
    (N28_2P3.pullAdd_const (hd.mono hA') (hi.mono hA') hU hb κ h).symm
  rw [h1, N4_6FieldCompose.pullAdd_comp (hd.mono hA') (hi.mono hA') hU (a := fun z => b z + κ) (hb.add continuousOn_const) hdg hig hg hc h,
    ← N28_2P3.pullAdd_const (g := fun z => b (g z) + c z) ((hd.mono hA').comp hdg hg) ((hi.mono hA').comp hig hg) (hU.comp hg)
      ((hb.comp hdg.continuousOn hg).add hc) κ h]
  exact N4_6FieldRead.pullAdd_congr_on h (fun z _ => rfl) fun z _ => by ring

/-- A field in a chart depends on its restriction to the image. -/
theorem pull_part {A A' D : Window} (hA' : A' ≤ D) (hdg : DifferentiableOn ℂ g (points A)) (hig : InjOn g (points A))
    (hg : MapsTo g (points A) (points A')) {c : ℂ → ℝ} (hc : ContinuousOn c (points A)) (k : Fld D) :
    pullAdd A g c k = pullAdd A g c (restrictField A' k) := by
  rw [restrict_pull hA', N4_6FieldCompose.pullAdd_comp (f := fun z : ℂ => z) (a := fun _ => 0) differentiableOn_id (injOn_id _) (fun z hz => hA' hz)
    continuousOn_const hdg hig hg hc k]
  exact N4_6FieldRead.pullAdd_congr_on k (fun z _ => rfl) fun z _ => (zero_add _).symm

section Match

variable {φ : ℝ} {i : Chx} {a : Stage} {t : ℝ≥0} {h : Fld U} {k k' : HField} {v : SlitView} {L τ : ℂ → ℂ} {β : ℂ → ℝ}

theorem unzip_facts {q : ℝ} (hR : Rgl q a) (t : ℝ≥0) : DifferentiableOn ℂ (a.unzip t) H ∧ InjOn (a.unzip t) H ∧ MapsTo (a.unzip t) H H ∧
    Lift H (a.unzip t) fun z => -N40_4Fin.lg a t z := by
  have hW : Continuous a.toDrive.realDriver := hR.w_cont.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by unfold Drive.realDriver; rw [Real.toNNReal_zero]; exact hR.w_zero
  refine ⟨QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 t.coe_nonneg, QuantumZipper.RS.injOn_fwdMapInv_H hW hW0 t.coe_nonneg,
    fun z hz => ?_, N43_5Fin.lift_unzip hW hW0 t.coe_nonneg⟩
  have h1 : a.unzip t z ∈ QuantumZipper.H \ QuantumZipper.fwdHull a.toDrive.realDriver t :=
    (QuantumZipper.RS.image_fwdMapInv_H hW hW0 t.coe_nonneg).subset ⟨z, hz, rfl⟩
  exact h1.1

/-- **The active field of the partner after the stop.** -/
theorem active_read (hR : Rgl p.q a) (hi : i.Ok) (hb : Brs χ Λ α) (hd : DifferentiableOn ℂ χ H) (hinj : InjOn χ H) (hU : MapsTo χ H (points U))
    (hu : MapsTo (a.unzip t) (points i.N₁.middle.inside) (points i.N₀.middle.inside))
    (hk : restrictField i.N₀.middle.inside k = fldIn p i.N₀ χ Λ α h) :
    ∃ κ, restrictField i.N₁.middle.inside (a.active p.q k t) =
      shift (pullAdd i.N₁.middle.inside (χ ∘ a.unzip t) (brn p (Λ ∘ a.unzip t) fun z => α (a.unzip t z) + -N40_4Fin.lg a t z) h) κ := by
  obtain ⟨ud, ui, um, hl⟩ := unzip_facts hR t
  have h1 : points i.N₁.middle.inside ⊆ H := N4_1.inside_le_hWin hi.valid₁.2.1
  have h0 : points i.N₀.middle.inside ⊆ H := N4_1.inside_le_hWin hi.valid₀.2.1
  have cl : ContinuousOn (fun z => chi p.q * N40_4Fin.lg a t z) H :=
    ((continuousOn_const (c := -chi p.q)).mul hl.1).congr fun z _ => by simp only [Pi.mul_apply]; ring
  have e1 : restrictField i.N₁.middle.inside (a.active p.q k t) = pullAdd i.N₁.middle.inside (a.unzip t) (fun z => chi p.q * N40_4Fin.lg a t z) k :=
    restrict_view (U := hWin) (N4_1.inside_le_hWin hi.valid₁.2.1) ud ui (by rw [N4_1.points_hWin]; exact um) cl k
  refine ⟨pinc p.q i.N₀.middle.inside (pullAdd i.N₀.middle.inside χ (brn p Λ α) h), ?_⟩
  rw [e1, pull_part (N4_1.inside_le_hWin hi.valid₀.2.1) (ud.mono h1) (ui.mono h1) hu (cl.mono h1) k, hk]
  unfold fldIn pin
  rw [pull_shift h0 hd hinj (hU.mono_left h0) (hb.cont.mono h0) (ud.mono h1) (ui.mono h1) hu (cl.mono h1)]
  congr 1
  refine N4_6FieldRead.pullAdd_congr_on h (fun z _ => rfl) fun z _ => ?_
  show brn p Λ α (a.unzip t z) + chi p.q * N40_4Fin.lg a t z = _
  unfold brn Seed.σ
  simp only [Function.comp_apply]
  ring

/-- **The field of the view in the inlay.** -/
theorem local_read (hBC : B ≤ C) (hCU : C ≤ U) (hv : v.valid B) (hL : v.lifts L α) {N N₁ : Nest} (hN : N.valid) (hN₁ : N₁.valid)
    (td : DifferentiableOn ℂ τ H) (ti : InjOn τ H) (tm : MapsTo τ H (points N.middle.inside)) (hβ : ContinuousOn β H)
    (hk : restrictField N.middle.inside (v.field p φ L α (restrictField C h)) = restrictField N.middle.inside k') :
    ∃ κ, (launchOf .bare τ β).localField N₁ p.q k' =
      shift (pullAdd N₁.middle.inside (localCoord v.f ∘ τ) (brn p (L ∘ τ) fun z => α (τ z) + β z) h) κ := by
  have hF := view_conf hv
  have h1 : points N₁.middle.inside ⊆ H := N4_1.inside_le_hWin hN₁.2.1
  have hM : N.middle.inside ≤ hWin := N4_1.inside_le_hWin hN.2.1
  have hMH : points N.middle.inside ⊆ H := hM
  have hC : MapsTo (localCoord v.f) H (points C) := fun z hz => hBC (hv.1 (hF.2.mapsTo hz))
  have csh : ContinuousOn (viewShift p φ L α) H := N30_4Fin.HD.cont (shift_harm hv hL)
  have cb : ContinuousOn (fun z => -chi p.q * β z) H := continuousOn_const.mul hβ
  refine ⟨φ * p.σ, ?_⟩
  rw [N28_2P2.launchOf_field]
  show pullAdd N₁.middle.inside τ (fun z => -chi p.q * β z) k' = _
  rw [pull_part hM (td.mono h1) (ti.mono h1) (tm.mono_left h1) (cb.mono h1) k', ← hk]
  have e1 : restrictField N.middle.inside (v.field p φ L α (restrictField C h)) = pullAdd N.middle.inside (localCoord v.f) (viewShift p φ L α) h := by
    show restrictField N.middle.inside (pullAdd hWin (localCoord v.f) (viewShift p φ L α) (restrictField C h)) = _
    rw [restrict_view hM hF.1 hF.2.injOn hC csh, ← pull_part hCU (hF.1.mono hMH) (hF.2.injOn.mono hMH) (hC.mono_left hMH) (csh.mono hMH) h]
  have hbr : Brs (localCoord v.f) L α := ⟨hL.1, hL.2.1, hL.2.2⟩
  have e2 : pullAdd N.middle.inside (localCoord v.f) (viewShift p φ L α) h = shift (pullAdd N.middle.inside (localCoord v.f) (brn p L α) h) (φ * p.σ) := by
    rw [← N28_2P3.pullAdd_const (hF.1.mono hMH) (hF.2.injOn.mono hMH) ((hC.mono_left hMH).mono_right hCU) (hbr.cont.mono hMH)]
    exact N4_6FieldRead.pullAdd_congr_on h (fun z _ => rfl) fun z _ => by unfold viewShift brn; ring
  rw [e1, e2, pull_shift hMH hF.1 hF.2.injOn ((hC.mono_left hMH).mono_right hCU) (hbr.cont.mono hMH) (td.mono h1) (ti.mono h1) (tm.mono_left h1) (cb.mono h1)]
  congr 1
  refine N4_6FieldRead.pullAdd_congr_on h (fun z _ => rfl) fun z _ => ?_
  show brn p L α (τ z) + -chi p.q * β z = _
  unfold brn Seed.σ
  simp only [Function.comp_apply]
  ring

/-- **The two fields are equal**, if both have their additive constant. -/
theorem field_match (hR : Rgl p.q a) (hi : i.Ok) (hb : Brs χ Λ γ) (hd : DifferentiableOn ℂ χ H) (hinj : InjOn χ H) (hU : MapsTo χ H (points U))
    (hu : MapsTo (a.unzip t) (points i.N₁.middle.inside) (points i.N₀.middle.inside))
    (hk : restrictField i.N₀.middle.inside k = fldIn p i.N₀ χ Λ γ h) (hBC : B ≤ C) (hCU : C ≤ U) (hv : v.valid B) (hL : v.lifts L α)
    {N : Nest} (hN : N.valid) (hτ : Inlay i.N₁ (τ '' H) (τ Complex.I) τ β) (tm : MapsTo τ H (points N.middle.inside))
    (he : ∀ z ∈ H, localCoord v.f (τ z) = χ (a.unzip t z))
    (hk' : restrictField N.middle.inside (v.field p φ L α (restrictField C h)) = restrictField N.middle.inside k')
    (hV : restrictField i.N₁.middle.inside (a.active p.q k t) ∈ Vn p.q i.N₁.middle.inside)
    (hV' : (launchOf .bare τ β).localField i.N₁ p.q k' ∈ Vn p.q i.N₁.middle.inside) :
    (launchOf .bare τ β).localField i.N₁ p.q k' = restrictField i.N₁.middle.inside (a.active p.q k t) := by
  obtain ⟨ud, ui, um, hl⟩ := unzip_facts hR t
  have hF := view_conf hv
  have h1 : points i.N₁.middle.inside ⊆ H := N4_1.inside_le_hWin hi.valid₁.2.1
  have hMH : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  have ti : InjOn τ H := hτ.bij.injOn
  obtain ⟨κ₁, k1⟩ := active_read hR hi hb hd hinj hU hu hk
  obtain ⟨κ₂, k2⟩ := local_read (N₁ := i.N₁) hBC hCU hv hL hN hi.valid₁ hτ.holo ti tm hτ.lift.1 hk'
  have b1 := hb.comp hd ud um hl
  have hbr : Brs (localCoord v.f) L α := ⟨hL.1, hL.2.1, hL.2.2⟩
  have b2 := hbr.comp hF.1 hτ.holo (tm.mono_right hMH) hτ.lift
  have b2' : Brs (χ ∘ a.unzip t) (L ∘ τ) fun z => α (τ z) + β z := by
    refine ⟨b2.log, fun z hz => (b2.exp z hz).trans (he z hz), b2.lift.1, fun z hz => ?_⟩
    have h3 : (localCoord v.f ∘ τ) =ᶠ[𝓝 z] (χ ∘ a.unzip t) := eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hz) fun w hw => he w hw
    rw [← h3.deriv_eq]; exact b2.lift.2 z hz
  obtain ⟨κ, hκ⟩ := b1.diff (p := p) b2'
  have e3 : pullAdd i.N₁.middle.inside (localCoord v.f ∘ τ) (brn p (L ∘ τ) fun z => α (τ z) + β z) h =
      shift (pullAdd i.N₁.middle.inside (χ ∘ a.unzip t) (brn p (Λ ∘ a.unzip t) fun z => γ (a.unzip t z) + -N40_4Fin.lg a t z) h) κ := by
    rw [← N28_2P3.pullAdd_const ((hd.comp ud um).mono h1) ((hinj.comp ui um).mono h1) ((hU.comp um).mono_left h1) (b1.cont.mono h1)]
    exact N4_6FieldRead.pullAdd_congr_on h (fun z hz => he z (h1 hz)) fun z hz => hκ z (h1 hz)
  refine vn_eq (rim_cap hi.valid₁.2.1) hV hV' (κ := κ + κ₂ - κ₁) ?_
  rw [k2, e3, k1, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
  congr 1; ring

end Match

end IGBlueprint.Lib.N37_4Fin
