import IGBlueprint.Lib.N50_2FinGbv
import IGBlueprint.Lib.N50_2FinNas

/-!
# Node 50.2: `LaterStep`

`not_later`: a disk of the band inside the common disk lies over no lens at the walls of `u`. `late_det`: the statement for one host. `laterStep`: **the cells
behind the common disk.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N63_1Fin (Arcs)
open IGBlueprint.Lib.N57_2Fin (clH_half gi coverIn_pt gi_mem H_ne Gc)
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H convex_H)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {d : Host} {F : SphereMap} {C T : Chamber} {Z : BankPair} {Φ : SphereMap} {ζ : ℂ → ℂ} {j : ℤ} {l l₁ : Lens}

theorem win_ch {l : Lens} (hv : l.valid) (z : ℂ) : onSphere (l.window z) = l.chartAt z '' half := by
  show pt '' points _ = _
  rw [N34_5FinPrj.points_window, ← N34_5FinPrj.project_image hv, image_image, image_image]
  show _ = l.chartAt z '' (pt '' H)
  rw [image_image]
  exact image_congr fun ζ hζ => (N34_5FinPrj.chartAt_pt hv z hζ).symm

theorem dil_cancel {a : ℝ} (ha : 0 < a) (p : Sph) : dilation a (dilation a⁻¹ p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

theorem dil_clh {a : ℝ} (ha : 0 < a) {p : Sph} (hp : p ∈ closure half) : dilation a p ∈ closure half := by
  rcases N47_2FinLaw.half_cases hp with rfl | ⟨w, hw, rfl⟩
  · exact N17_2Chart.pole_mem
  · exact clH_half (dil_cl ha hw)

/-- The label of the upper disk is not a value over the target. -/
theorem ovr_ne (hc : d.clean) (S : Site d) {p : Sph} (hp : p ∈ half) : ovr d p ≠ pt d.z := by
  obtain ⟨v, hv, rfl⟩ := hp
  show d.inC (coverIn d.q (pt v)) ≠ _
  rw [coverIn_pt hv, show d.inC (pt (gi d.q v)) = pt (d.C.project (gi d.q v) + d.z) from N34_5FinPrj.chartAt_pt hc.2.1.1.1 d.z (gi_mem S.q_mem hv)]
  intro e
  have h1 := OnePoint.coe_injective e
  exact Complex.exp_ne_zero _ (add_eq_right.1 h1)

/-- **A disk inside the common disk lies over no lens at the walls of `u`.** -/
theorem not_later (hc : d.clean) (S : Site d) (R : resolved d) (hU : Lsf d) (hF : Fra d F C) (hs : T.U ⊆ half) (hTC : T.U ⊆ C.U) (hl : Ltr d T l) : False := by
  have vl := hl.1.1.1.1
  have hw := win_ch vl d.u
  have hwV := win_ch S.walls.1.1 d.u
  -- a point of the lens
  have h1 : l.chartAt d.u (pt Complex.I) ∈ onSphere (l.window d.u) := hw ▸ ⟨_, ⟨_, I_mem, rfl⟩, rfl⟩
  obtain ⟨p, hp, e⟩ := hl.2.surjOn h1
  have hpV : ovr d p ∈ onSphere (d.V.window d.u) := by
    obtain ⟨p', ⟨z, hz, rfl⟩, e'⟩ := hF.strip'.1.1.1.2.2.1.surjOn (hTC hp)
    have h2 : p = pt (Rch F z) := by rw [hF.val (subset_closure hz)]; exact e'.symm
    have h3 := hF.rmaps hz
    have h4 : ovr d p = pt (d.V.project (Pv d z) + d.u) := by
      rw [h2]
      show d.inC (coverIn d.q (pt (Rch F z))) = _
      rw [coverIn_pt h3, show d.inC (pt (gi d.q (Rch F z))) = pt (d.C.project (gi d.q (Rch F z)) + d.z) from
        N34_5FinPrj.chartAt_pt hc.2.1.1.1 d.z (gi_mem S.q_mem h3), proj_eq hc S R hF hz]
    rw [h4, hwV]
    exact ⟨_, ⟨_, Pv_mem S hz, rfl⟩, N34_5FinPrj.chartAt_pt S.walls.1.1 d.u (Pv_mem S hz)⟩
  rw [e] at hpV
  obtain ⟨x, hx, ex⟩ := h1
  obtain ⟨y, hy, ey⟩ := hpV
  have hxy : x = y := OnePoint.coe_injective (ex.trans ey.symm)
  have h2 := (hU.uni l d.V hl.1 ⟨S.walls, S.scaled⟩ x hx (hxy ▸ hy)).1
  -- the two windows are the same, so the label of the upper disk is a value
  have h3 : onSphere (d.V.window d.u) ⊆ onSphere (l.window d.u) := by
    rw [hw, hwV]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq, h2 (subset_closure hq)⟩
  have h4 : pt d.z ∈ onSphere (d.V.window d.u) := by
    refine ⟨d.z, ?_, rfl⟩
    rw [N34_5FinPrj.points_window]
    exact ⟨_, S.z_mem, sub_add_cancel _ _⟩
  obtain ⟨p', hp', e'⟩ := hl.2.surjOn (h3 h4)
  exact ovr_ne hc S (hs hp') e'

/-- **The cells behind the common disk, for one host.** -/
theorem late_det (hK : narrow d.K) (hc : d.clean) (S : Site d) (R : resolved d) (hf : Fct d.K (depth d) (field d)) (hTm : Tame d) (hX : N63_1Fin.Sit d)
    (hA : Arcs d.K (depth d) (field d)) (hN : ∀ s e, boundaryValue (d.native s) e.ray (d.genuine s e)) (Rr : Rgd d.q (RT d.K d.q d.g))
    (hm : Mis (RT d.K d.q d.g)) (hU : Lsf d) (hF : Fra d F C) (hZ : BandEq d F C Z) (hL : Lat d F C Z Φ ζ j) (hT : T ∈ Z.disks) (hl : Ltr d T l) :
    ∃ (c : RoundCell) (a : ℝ) (ha : 0 < a), Val d Z T c ∧ EqOn (ovr d ∘ c.f) (l.chartAt d.u ∘ dilation a) (closure half) ∧
      c.coverField d.K d.q d.g = dilField (inv_pos.2 (inv_pos.2 ha)) (low d l) ∧
      T.piece (pth d) = (Gc d.K (low d l)).map (c.f ∘ dilation a⁻¹ ∘ exchange) := by
  have hs : T.U ⊆ half := hZ.bnd.shape.2.2.2.2.1.2.2.2 T hT
  rcases hL.late T hT with h | ⟨l₁, h⟩
  · exact (not_later hc S R hU hF hs h hl).elim
  -- the grounded chart
  have hG : Gst Z (pth d) T (Φ ∘ l₁.chart) := gst_of hZ hT (fits_of_strip hT (fun e => N17_2Comp.pole_not_mem_half (hs e)) h.strip)
  obtain ⟨τ, hτ⟩ := hG.ground
  -- the two lenses are one
  have hI : (Φ ∘ l₁.chart) (pt Complex.I) ∈ T.U := hG.memU I_mem
  have hw₁ := win_ch h.wal.1.1.1 d.u
  have h1 : l₁.chartAt d.u (pt Complex.I) ∈ onSphere (l₁.window d.u) := hw₁ ▸ ⟨_, ⟨_, I_mem, rfl⟩, rfl⟩
  have h2 : l₁.chartAt d.u (pt Complex.I) ∈ onSphere (l.window d.u) := by
    rw [← h.lies (clH_half (subset_closure I_mem))]; exact hl.2.mapsTo hI
  obtain ⟨x, hx, ex⟩ := h1
  obtain ⟨y, hy, ey⟩ := h2
  have hxy : x = y := OnePoint.coe_injective (ex.trans ey.symm)
  obtain ⟨u1, u2⟩ := hU.uni l l₁ hl.1 h.wal x (hxy ▸ hy) hx
  -- the period
  obtain ⟨t, hCt, hrun⟩ := ctr_of hc S hTm hF hZ hf hL
  obtain ⟨ρ, hρ⟩ := hCt.ground
  obtain ⟨s₀, v, tt, W⟩ := wlk_of hc S hTm hF hZ hL (hU.wpa .right) (hCt.time .right) (hrun .right)
  obtain ⟨δ, P, hP⟩ := pdt_of S R hF hL
  obtain ⟨Lz, hLz⟩ := N29_5Fin.exists_pairLift convex_H isOpen_H ⟨Complex.I, I_mem⟩ (T := closure H \ {0}) (fun v hv => ⟨subset_closure hv, H_ne hv⟩)
    (fun v hv => hv.1) hL.zet.diff hL.zet.cont hL.zet.inj
  obtain ⟨n, hn, hdev⟩ := low_rel (W := fun s => wk Z s) S R hF hL hP hU.wpa hLz hρ W
  have hAex := disk_form hK hX hc S R hF hA hN hCt hρ
  have hstar := fun z hz => late_star h hL.zet hG hτ hU.wpa hLz W hdev (fun v hv => etg_eq hc S R hF hL hP hLz hρ.pair hAex hn hv) (z := z) hz
  have hlow := late_low hK hc S h hG hτ.pair hl.2.injOn hstar
  -- the cell
  obtain ⟨c, a, ha, c1, c2, c3⟩ := val_of hK S.q_mem Rr hm hG hτ
  refine ⟨c, a, ha, c3, fun p hp => ?_, by rw [u2]; exact late_field S hG hτ.pair hlow ha c1 c2, ?_⟩
  · have hd : dilation a p ∈ closure half := dil_clh ha hp
    show ovr d (c.f p) = l.chartAt d.u (dilation a p)
    rw [c1, u1 hd]
    exact h.lies hd
  · rw [u2, h.piece, c1]
    congr 1
    funext p
    show Φ (l₁.chart (exchange p)) = Φ (l₁.chart (dilation a (dilation a⁻¹ (exchange p))))
    rw [dil_cancel ha]

/-- **The cells behind the common disk.** -/
theorem laterStep : LaterStep := by
  intro I K z L R hK hR
  filter_upwards [siteStep I K z L R hK hR, resStep I K z L R hK hR, fct_host I hK hR, tame_ae I K z L R hK hR, N63_1Fin.sitStep I K z L R hK hR,
    N63_1Fin.arcsStep I K z L R hK hR, N63_1Fin.natStep I K z L R hK hR, rad_ae I K z L R hK hR, rmis_ae I K z L R hK hR, lensAe I K z L R hK hR,
    latAe I K z L R hK hR] with h a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 i j hc F C Z hF hC hZ T hT l hl
  obtain ⟨Φ, ζ, m, hL⟩ := a11 i j hc F C Z hF hC hZ
  exact late_det hK hc (a1 i j hc) (a2 i j hc) (a3 i j hc) (a4 i j hc) (a5 i j hc) (a6 i j hc) (a7 i j hc) (a8 i j hc) (a9 i j hc) (a10 i j hc)
    hF hZ hL hT hl

end IGBlueprint.Lib.N50_2Fin
