import IGBlueprint.Lib.N64_8FinInc

/-!
# Node 64.8: the pair of the two charts

`pr`: the hypotheses of `Pr.pair` hold. `pair_inj`: the pair of the chart of the exit and of the inclusion is injective on the closed half-plane.
`incl`, `incl_eq`: the inclusion is the only one. `chord`: the chart of the region of the exit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N49_3Fin (toH toD pt_toD toH_toD toD_toH norm_toD continuous_toH continuousOn_toD toH_mem_half toD_mem_D)
open IGBlueprint.Lib.N57_2Fin (Kap)

local notation "I" => unitInterval

/-- The clauses of `Tra.inclusion`. -/
def Incl (u : ℂ) (r : Radial) (F : SphereMap) (x : HalfPath) (ρ s : ℝ≥0) (G : SphereMap) : Prop :=
  ContinuousOn G (closure half) ∧ MapsTo G (closure half) (closure disc) ∧
    MapsTo G half disc ∧ DifferentiableOn ℂ (localCoord G) H ∧
    EqOn ((diskToHalf u ∘ atInfinity (r.inv s)) ∘ G) (coverIn u ∘ (F ∘ x.f ρ)) (closure half)

theorem cl_disc {c : ℂ} (hc : c ∈ closure D) : pt c ∈ closure disc := image_closure_subset_closure_image OnePoint.continuous_coe ⟨c, hc, rfl⟩

namespace Box

variable {u : ℂ} {r : Radial} {κ : ℝ≥0 → ℝ} {X : ℝ → Sph} {U : Region} {F : SphereMap} {a b : ℝ} (h : Box u r X U F a b) (k : Kap r κ)
  {ρ s : ℝ≥0} (hs : κ s = tm a b ρ)
include h k hs

theorem pr : Pr (fx (raw F X a b) ρ) (fun z => value (Gs u r F (raw F X a b) ρ s (pt z))) (fun w => qq u F (pt w)) (r.inv s) := by
  have hv := h.raw_valid
  have hf := f_spec hv ρ
  obtain ⟨mc, md, hb, hi, -⟩ := h.whole.gen s
  have hg : ∀ z ∈ H, value (Gs u r F (raw F X a b) ρ s (pt z)) = r.g s (qq u F (pt (fx (raw F X a b) ρ z))) := fun z hz => by
    rw [h.gs_half k hs hz]; rfl
  have hcm : ∀ z : ℂ, 0 ≤ z.im → value (Gs u r F (raw F X a b) ρ s (pt z)) ∈ closure D ∧
      r.inv s (value (Gs u r F (raw F X a b) ρ s (pt z))) = qq u F (pt (fx (raw F X a b) ρ z)) := fun z hz => by
    obtain ⟨c, hc, e, h1⟩ := h.gs_spec k hs (mem_shut.2 hz)
    rw [e]; rw [f_eq hv ρ hz] at h1; exact ⟨hc, h1⟩
  exact {
    fc := hf.continuousOn
    fd := hf.differentiableOn
    fi := hf.injOn
    fo := fx_open hv ρ
    fH := fun z hz => fx_H hv ρ hz
    fb := fun z hz => fx_im hv ρ hz
    fr := fx_real hv ρ
    bdd := hf.bdd
    gc := fun z hz => by
      obtain ⟨c, -, e, -⟩ := h.gs_spec k hs (mem_shut.2 hz)
      have h1 : ContinuousWithinAt (fun z => Gs u r F (raw F X a b) ρ s (pt z)) {z : ℂ | 0 ≤ z.im} z :=
        (h.gs_cont k hs _ (mem_shut.2 hz)).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => mem_shut.2 hw
      have h2 : ContinuousAt value (Gs u r F (raw F X a b) ρ s (pt z)) := by rw [e]; exact N59_2Fin.continuousAt_value
      exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => Gs u r F (raw F X a b) ρ s (pt z)) h2 h1
    gi := fun z hz z' hz' e => by
      have e1 := congrArg (r.inv s) e
      rw [(hcm z (show (0:ℝ) < z.im from hz).le).2, (hcm z' (show (0:ℝ) < z'.im from hz').le).2] at e1
      exact hf.injOn hz hz' (h.qq_sep (fx_H hv ρ hz) (show (0:ℝ) < _ from fx_H hv ρ hz').le e1)
    gD := fun z hz => (hcm z hz).1
    mc := mc
    mi := hb.injOn
    mo := fun V hV hVo => RadGen.isOpen_image_radialInv h.mW hVo hV
    mb := fun z hz hz' => by
      have h1 := N23_1.radialInv_circle_mem_frontier h.gen.cont (h.whole.gen s) hz
      have h2 := RadGen.isOpen_radialDomain (W := r.W) (T := s) h.mW
      rw [h2.frontier_eq] at h1
      rw [show r.inv s '' D = radialDomain r.W s from hb.image_eq] at hz'
      exact h1.2 hz'
    qc := h.qq_cont
    qo := fun V hV hVo => h.qq_open hV hVo
    qi := fun z hz w hw e => h.qq_sep hz hw e
    comm := fun z hz => (hcm z hz).2
    surv := fun w hw hw' => by
      rw [show r.inv s '' D = radialDomain r.W s from hb.image_eq] at hw'
      exact (h.q_dom k hs hw).1 hw' }

theorem incl : Incl u r F (raw F X a b) ρ s (Gs u r F (raw F X a b) ρ s) := by
  have hv := h.raw_valid
  have hp := h.pr k hs
  refine ⟨h.gs_cont k hs, fun y hy => ?_, ?_, ?_, fun y hy => ?_⟩
  · obtain ⟨c, hc, e, -⟩ := h.gs_spec k hs hy
    rw [e]; exact cl_disc hc
  · rintro _ ⟨z, hz, rfl⟩
    rw [h.gs_half k hs hz]; exact ⟨_, (h.g_spec k hs hz).1, rfl⟩
  · have h1 : DifferentiableOn ℂ (fun z => r.g s (qq u F (pt (fx (raw F X a b) ρ z)))) H := by
      have h2 : DifferentiableOn ℂ (radialMap r.W s) (radialDomain r.W s) := fun z hz =>
        (N21_1Pair.radialMap_deriv_inverse h.mW hz).differentiableAt.differentiableWithinAt
      exact h2.comp (h.qq_diff.comp (f_spec hv ρ).differentiableOn fun z hz => fx_H hv ρ hz) fun z hz => (h.q_dom k hs (fx_H hv ρ hz)).2 ⟨z, hz, rfl⟩
    refine h1.congr fun z hz => ?_
    show value (Gs u r F (raw F X a b) ρ s (pt z)) = _
    rw [h.gs_half k hs hz]; rfl
  · obtain ⟨c, hc, e, h1⟩ := h.gs_spec k hs hy
    show diskToHalf u (atInfinity (r.inv s) (Gs u r F (raw F X a b) ρ s y)) = coverIn u (F ((raw F X a b).f ρ y))
    rw [e, show atInfinity (r.inv s) (pt c) = pt (r.inv s c) from rfl, h1]
    refine toH_toD h.hu ?_
    induction y using OnePoint.rec with
    | infty =>
      rw [show (raw F X a b).f ρ OnePoint.infty = pole from f_pole hv ρ]
      have h2 := ((h.cont.comp h.Fc fun y hy => h.F_cl hy) pole N17_2Chart.pole_mem).mono (subset_closure (s := half)) |>.mem_closure_image N17_2Chart.pole_mem
      refine closure_mono ?_ h2
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact P_half h.hu (h.sub (h.FU hz))
    | coe z => rw [show (raw F X a b).f ρ (z : Sph) = _ from f_eq hv ρ (mem_shut.1 hy)]; exact h.Q_cl (fx_im hv ρ (mem_shut.1 hy))

/-- **There is only one inclusion.** -/
theorem incl_eq {G : SphereMap} (hG : Incl u r F (raw F X a b) ρ s G) : EqOn G (Gs u r F (raw F X a b) ρ s) (closure half) := by
  obtain ⟨g1, -, g3, -, g5⟩ := hG
  refine Set.EqOn.of_subset_closure ?_ g1 (h.gs_cont k hs) subset_closure subset_rfl
  rintro _ ⟨z, hz, rfl⟩
  have hv := h.raw_valid
  obtain ⟨c, hc, e⟩ := g3 ⟨z, hz, rfl⟩
  have h1 := g5 (subset_closure (⟨z, hz, rfl⟩ : pt z ∈ half))
  have h2 : toH u (r.inv s c) = coverIn u (F ((raw F X a b).f ρ (pt z))) := by
    refine Eq.trans ?_ h1
    show _ = diskToHalf u (atInfinity (r.inv s) (G (pt z)))
    rw [← e]; rfl
  rw [f_eq hv ρ (show (0:ℝ) < z.im from hz).le, ← h.toH_qq (fx_im hv ρ (show (0:ℝ) < z.im from hz).le)] at h2
  have h3 := N51_1Fin.Tre.toH_inj h.hu h2
  rw [h.gs_half k hs hz, ← e, ← h3]
  exact congrArg pt (((h.whole.gen s).2.2.2.1).1 hc).symm

/-- **The pair is injective.** -/
theorem pair_inj : InjOn (fun y => (F ((raw F X a b).f ρ y), Gs u r F (raw F X a b) ρ s y)) (closure half) := by
  have hv := h.raw_valid
  have hp := h.pr k hs
  have hfm : ∀ y ∈ closure half, (raw F X a b).f ρ y ∈ closure half := fun y hy => by
    induction y using OnePoint.rec with
    | infty => rw [show (raw F X a b).f ρ OnePoint.infty = pole from f_pole hv ρ]; exact N17_2Chart.pole_mem
    | coe z => rw [show (raw F X a b).f ρ (z : Sph) = _ from f_eq hv ρ (mem_shut.1 hy)]; exact mem_shut.2 (fx_im hv ρ (mem_shut.1 hy))
  intro y hy y' hy' e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e3 := h.strip.2 (hfm y hy) (hfm y' hy') e1
  induction y using OnePoint.rec with
  | infty =>
    induction y' using OnePoint.rec with
    | infty => rfl
    | coe z' =>
      rw [show (raw F X a b).f ρ OnePoint.infty = pole from f_pole hv ρ, show (raw F X a b).f ρ (z' : Sph) = _ from f_eq hv ρ (mem_shut.1 hy')] at e3
      exact absurd e3.symm (OnePoint.coe_ne_infty _)
  | coe z =>
    induction y' using OnePoint.rec with
    | infty =>
      rw [show (raw F X a b).f ρ OnePoint.infty = pole from f_pole hv ρ, show (raw F X a b).f ρ (z : Sph) = _ from f_eq hv ρ (mem_shut.1 hy)] at e3
      exact absurd e3 (OnePoint.coe_ne_infty _)
    | coe z' =>
      have hz := mem_shut.1 hy
      have hz' := mem_shut.1 hy'
      rw [show (raw F X a b).f ρ (z : Sph) = _ from f_eq hv ρ hz, show (raw F X a b).f ρ (z' : Sph) = _ from f_eq hv ρ hz'] at e3
      have e4 := OnePoint.coe_injective e3
      have e5 : value (Gs u r F (raw F X a b) ρ s (pt z)) = value (Gs u r F (raw F X a b) ρ s (pt z')) := congrArg value e2
      have hre : ∀ w : ℂ, 0 = w.im → w = ((w.re : ℝ) : ℂ) := fun w hw => Complex.ext (by simp) (by simp [← hw])
      congr 1
      rcases hz.eq_or_lt with h1 | h1 <;> rcases hz'.eq_or_lt with h2 | h2
      · rw [hre z h1, hre z' h2] at e4 e5 ⊢
        rcases lt_trichotomy z.re z'.re with h3 | h3 | h3
        · exact (hp.pair h3 e4 e5).elim
        · rw [h3]
        · exact (hp.pair h3 e4.symm e5.symm).elim
      · rw [hre z h1] at e4; exact absurd ⟨z', h2, e4.symm⟩ (hp.fr _)
      · rw [hre z' h2] at e4; exact absurd ⟨z, h1, e4⟩ (hp.fr _)
      · exact hp.fi h1 h2 e4

omit k hs in
/-- **Only the pole goes to the exit.** -/
theorem pole_only : {y ∈ closure half | F ((raw F X a b).f ρ y) = X b} = {pole} := by
  have hv := h.raw_valid
  ext y; constructor
  · rintro ⟨hy, e⟩
    rw [← h.F1] at e
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hz := mem_shut.1 hy
      rw [show (raw F X a b).f ρ (z : Sph) = _ from f_eq hv ρ hz] at e
      exact absurd (h.strip.2 (mem_shut.2 (fx_im hv ρ hz)) N17_2Chart.pole_mem e) (OnePoint.coe_ne_infty _)
  · rintro rfl
    exact ⟨N17_2Chart.pole_mem, by rw [f_pole hv ρ, h.F1]⟩

omit k in
/-- **The chart of the region of the exit.** -/
theorem chord : ChordChart (F ∘ (raw F X a b).f ρ) (activeRegion U (X b) (X '' Icc a (κ s))) (F ((raw F X a b).f ρ (pt 0))) (X b) := by
  have hv := h.raw_valid
  have hh := hydro_of hv ρ
  have hE : (raw F X a b).exterior ρ = fx (raw F X a b) ρ '' H := by rw [ext_eq hv, fx_image hv]
  have hV : activeRegion U (X b) (X '' Icc a (κ s)) = F '' (pt '' (fx (raw F X a b) ρ '' H)) := by rw [hs, h.region_ext, hE]
  have hfH : ∀ y ∈ half, (raw F X a b).f ρ y ∈ pt '' (fx (raw F X a b) ρ '' H) := by
    rintro _ ⟨z, hz, rfl⟩; rw [f_eq hv ρ (show (0:ℝ) < z.im from hz).le]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hsub : pt '' (fx (raw F X a b) ρ '' H) ⊆ half := by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, fx_H hv ρ hz, rfl⟩
  have hfc : ContinuousOn ((raw F X a b).f ρ) (closure half) := hh.1.2
  have hfm : MapsTo ((raw F X a b).f ρ) (closure half) (closure half) := fun y hy => by
    refine closure_mono ?_ ((hfc y hy).mono subset_closure |>.mem_closure_image hy)
    rintro _ ⟨z, hz, rfl⟩; exact hsub (hfH z hz)
  have hc : ContinuousOn (F ∘ (raw F X a b).f ρ) (closure half) := h.Fc.comp hfc hfm
  have him : (F ∘ (raw F X a b).f ρ) '' half = F '' (pt '' (fx (raw F X a b) ρ '' H)) := by
    rw [image_comp]; congr 1
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact hfH z hz
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, f_eq hv ρ (show (0:ℝ) < z.im from hz).le⟩
  have hinj : InjOn (F ∘ (raw F X a b).f ρ) half := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
    have e1 := h.strip.2 (hfm (subset_closure ⟨z, hz, rfl⟩)) (hfm (subset_closure ⟨z', hz', rfl⟩)) e
    rw [f_eq hv ρ (show (0:ℝ) < z.im from hz).le, f_eq hv ρ (show (0:ℝ) < z'.im from hz').le] at e1
    rw [(f_spec hv ρ).injOn hz hz' (OnePoint.coe_injective e1)]
  have hopen : IsOpen (F '' (pt '' (fx (raw F X a b) ρ '' H))) := by
    have e : F '' (pt '' (fx (raw F X a b) ρ '' H)) = U ∩ InverseOn F (closure half) ⁻¹' (pt '' (fx (raw F X a b) ρ '' H)) := by
      ext y; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hz1 : z ∈ H := by obtain ⟨w, hw, rfl⟩ := hz; exact fx_H hv ρ hw
        exact ⟨h.FU hz1, z, hz, (h.inv_F (mem_shut.2 (show (0:ℝ) < z.im from hz1).le)).symm⟩
      · rintro ⟨hy, z, hz, e⟩
        refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
        rw [e]; exact (h.inv_spec (subset_closure hy)).2
    rw [e]
    exact (h.inv_cont.mono subset_closure).isOpen_inter_preimage h.Uo (OnePoint.isOpenMap_coe _ (fx_open hv ρ))
  have hhalf : IsRegion half := h.strip.1.1.1.1
  rw [hV]
  refine ⟨⟨⟨hhalf, ⟨hopen, ?_⟩, ⟨?_, hinj, ?_⟩, hc.mono subset_closure, ?_⟩, hc⟩, rfl, ?_⟩
  · rw [← him]; exact hhalf.2.image _ (hc.mono subset_closure)
  · rw [← him]; exact mapsTo_image _ _
  · rw [← him]; exact surjOn_image _ _
  · rintro z ⟨w, hw, e⟩ -
    rw [OnePoint.coe_injective e] at hw
    have h1 : DifferentiableAt ℂ (localCoord F) (fx (raw F X a b) ρ z) := h.F_diff (fx_H hv ρ hw)
    have h2 : DifferentiableAt ℂ (fx (raw F X a b) ρ) z := (f_spec hv ρ).differentiableOn.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)
    refine (h1.comp z h2).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw] with v hv'
    show value (F ((raw F X a b).f ρ (pt v))) = value (F (pt (fx (raw F X a b) ρ v)))
    rw [f_eq hv ρ (show (0:ℝ) < v.im from hv').le]
  · show F ((raw F X a b).f ρ pole) = X b
    rw [f_pole hv ρ, h.F1]

end Box

end IGBlueprint.Lib.N64_8Fin
