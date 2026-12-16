import IGBlueprint.Lib.N1_1TailClock
import IGBlueprint.Lib.N1_1LiftCut
import InteractingSLE.Spec.Supplement.GB6RelDrv
import InteractingSLE.Spec.Restart.ClockTrace
import InteractingSLE.Foundations.Loewner.ConformalImageFull
import InteractingSLE.Foundations.Loewner.YuanCorollary13Markov
import InteractingSLE.Spec.Sec7.Lemma76ExitChart
import InteractingSLE.Spec.Supplement.GW2BmSide
import InteractingSLE.WangWu.ReverseContactBdry
import InteractingSLE.WangWu.SideValues
import InteractingSLE.Spec.Supplement.Q3KernelTip
import InteractingSLE.Spec.RealContact.TermK2Ends
import InteractingSLE.Spec.ZhanGT4.A2Part3PC
import InteractingSLE.Spec.ZhanGT4.A2Part2Count

/-!
# Node 1.1, step 4(b): the link to the stop

For a good driven curve `c` of infinite capacity lifetime, cut at curve time `τ ∈ (0, 1)`:
* `cf c ∘ capInv` is a global continuous Loewner trace of the canonical driver (`isLoewnerTrace_trR`);
* the fill of the prefix is the Loewner hull at the capacity `T` of the cut (`Kx_eq_fwdHull`), so the
  boundary extension of the inverse mapping-out map of the prefix is `F̄_T(· − W_T)`
  (`invExt_Kx_eq`, item (a));
* a tail that is the image of a driven curve under `w ↦ F̄_T(α w + β)` has `β = 0`
  (`shift_eq_zero_of_tail`): the hulls of the shifted driver minus `β` are those of a local driver
  from `0`, and hulls determine the starting point (Leo's `eq_zero_of_fwdHull_eq_small`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal
  InteractingSLE.YuanCharacterisation

/-! ### A global trace for a driven curve of infinite capacity lifetime -/

/-- The canonical driver on real times. -/
def drvR (γ : ℝ → ℂ) (r : ℝ) : ℝ := segDriver γ r.toNNReal

/-- The capacity reparametrization on real times. -/
def trR (γ : ℝ → ℂ) (s : ℝ) : ℂ := γ (capInv γ s)

variable {γ : ℝ → ℂ}

theorem continuous_drvR (hγ : IsDrivenCurve γ) (hL : capLife γ = ⊤) : Continuous (drvR γ) :=
  (hγ.continuous_segDriver_of_capLife_eq_top hL).comp continuous_real_toNNReal

theorem drvR_zero (hγ : IsDrivenCurve γ) : drvR γ 0 = 0 := by
  simp only [drvR, Real.toNNReal_zero]
  exact hγ.segDriver_spec.1

theorem drvR_eq (r : ℝ≥0) : drvR γ r = segDriver γ r := by
  simp only [drvR, Real.toNNReal_coe]

theorem lt_capLife_top (hL : capLife γ = ⊤) (s : ℝ) : ENNReal.ofReal s < capLife γ := by
  rw [hL]
  exact ENNReal.ofReal_lt_top

/-- The capacity reparametrization up to `t` is the curve up to `capInv γ t`. -/
theorem image_trR (hγ : IsDrivenCurve γ) (hL : capLife γ = ⊤) {t : ℝ} (ht0 : 0 ≤ t) :
    trR γ '' Icc 0 t = γ '' Icc 0 (capInv γ t) := by
  ext z
  constructor
  · rintro ⟨s, ⟨hs0, hst⟩, rfl⟩
    refine ⟨capInv γ s, ⟨capInv_nonneg γ s, ?_⟩, rfl⟩
    rcases hst.lt_or_eq with hlt | heq
    · exact (hγ.capInv_lt_capInv hs0 hlt (lt_capLife_top hL t)).le
    · rw [heq]
  · rintro ⟨u, ⟨hu0, hut⟩, rfl⟩
    obtain ⟨-, htc⟩ := hγ.capInv_spec ht0 (lt_capLife_top hL t)
    refine ⟨capClock γ u, ⟨hγ.capClock_nonneg hu0, ?_⟩, ?_⟩
    · rw [← htc]
      exact hγ.strictMonoOn_capClock.monotoneOn hu0 (capInv_nonneg γ t) hut
    · simp only [trR, hγ.capInv_eq hu0]

/-- **A driven curve of infinite capacity lifetime is a global Loewner trace** of its canonical
driver, in capacity time. -/
theorem isLoewnerTrace_trR (hγ : IsDrivenCurve γ) (hL : capLife γ = ⊤) :
    IsLoewnerTrace (drvR γ) (trR γ) := by
  refine ⟨?_, fun s hs => ?_, fun t ht => ?_⟩
  · show γ (capInv γ 0) = 0
    rw [hγ.capInv_of_nonpos le_rfl, hγ.zero]
  · exact (hγ.continuousOn (capInv γ s) (capInv_nonneg γ s)).comp
      (hγ.continuousWithinAt_capInv hs (lt_capLife_top hL s)) fun r _ => capInv_nonneg γ r
  · rw [show drvR γ = fun r : ℝ => segDriver γ r.toNNReal from rfl,
      hγ.fwdHull_segDriver ht (lt_capLife_top hL t), image_trR hγ hL ht]

/-! ### Item (a): the hull map of the prefix -/

/-- **The fill of the prefix is the Loewner hull at the capacity of the cut.** -/
theorem Kx_eq_fwdHull {c : Curve} (hc : IsChord half (pt 0) pole c) (hfirst : c.times pole = {1})
    (hd : IsDrivenCurve (cf c)) (hL : capLife (cf c) = ⊤) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Kx (c.part 0 τ) = fwdHull (drvR (cf c)) (capClock (cf c) (τ / (1 - τ))) := by
  have hR : 0 ≤ τ / (1 - τ) := div_nonneg hτ0.le (by linarith)
  rw [Kx_part hc hfirst hτ0 hτ1, show drvR (cf c) = fun r : ℝ => segDriver (cf c) r.toNNReal from rfl,
    hd.fwdHull_segDriver (hd.capClock_nonneg hR) (lt_capLife_top hL _), hd.capInv_eq hR]

/-- **Item (a)**: `invExt (Kx x) w = F̄_T(w − W_T)` on `ℍ̄`, for the prefix `x = c.part 0 τ`,
`T` the capacity of the cut and `W` the canonical driver. -/
theorem invExt_Kx_eq {c : Curve} (hc : IsChord half (pt 0) pole c) (hfirst : c.times pole = {1})
    (hd : IsDrivenCurve (cf c)) (hL : capLife (cf c) = ⊤) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {w : ℂ} (hw : w ∈ Hbar) :
    invExt (Kx (c.part 0 τ)) w =
      extendFrom H (fwdMapInv (drvR (cf c)) (capClock (cf c) (τ / (1 - τ))))
        (w - drvR (cf c) (capClock (cf c) (τ / (1 - τ)))) := by
  have hR : 0 ≤ τ / (1 - τ) := div_nonneg hτ0.le (by linarith)
  rw [Kx_eq_fwdHull hc hfirst hd hL hτ0 hτ1]
  exact (isLoewnerTrace_trR hd hL).invExt_fwdHull_eq (continuous_drvR hd hL) (drvR_zero hd)
    (hd.capClock_nonneg hR) hw

/-! ### The shift of the tail -/

variable {W : ℝ → ℝ} {η : ℝ → ℂ}

/-- **The tail has no shift.** If `F̄_T(α δ([0, A]) + β)` is a piece `η([T, T + u])` of the trace
after `T` for every `A`, with `δ` driven, then `β = 0`. -/
theorem shift_eq_zero_of_tail (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) {δ : ℝ → ℂ} (hδ : IsDrivenCurve δ) (hδH : ∀ u, 0 ≤ u → δ u ∈ Hbar)
    {α β : ℝ} (hα : 0 < α)
    (himg : ∀ A, 0 ≤ A → ∃ u, 0 ≤ u ∧ extendFrom H (fwdMapInv W T) ''
      ((fun z => (α : ℂ) * z + β) '' (δ '' Icc 0 A)) = η '' Icc T (T + u)) : β = 0 := by
  set V := shiftDrive W T with hVdef
  have hV : Continuous V := QuantumZipper.RS.continuous_shiftDrive hW T
  have hV0 : V 0 = 0 := shiftDrive_zero W T
  set V' : ℝ → ℝ := fun s => V s + -β with hV'def
  have hV' : Continuous V' := hV.add continuous_const
  set ζ := dilC α⁻¹ δ with hζdef
  have hα' : 0 < α⁻¹ := inv_pos.2 hα
  have hζ : IsDrivenCurve ζ := isDrivenCurve_dilC hδ hα'
  have hK : ∀ A, 0 ≤ A → fwdHull V' (capClock ζ A) = fillH (ζ '' Icc 0 A) := fun A hA => by
    obtain ⟨u, hu, hAu⟩ := himg A hA
    have e1 : (fun z => (α : ℂ) * z + β) '' (δ '' Icc 0 A) =
        (fun z : ℂ => z + β) '' (ζ '' Icc 0 A) := by
      rw [image_image, image_image]
      refine image_congr fun v _ => ?_
      simp only [hζdef, dilC, inv_inv]
    rw [image_shift_tip hη hW hW0 hT hu, e1] at hAu
    have hζc : IsCompact (ζ '' Icc 0 A) :=
      isCompact_Icc.image_of_continuousOn (hζ.continuousOn.mono Icc_subset_Ici_self)
    have hBc : IsClosed ((fun z : ℂ => z + β) '' (ζ '' Icc 0 A)) :=
      (hζc.image (continuous_id.add continuous_const)).isClosed
    have hBH : (fun z : ℂ => z + β) '' (ζ '' Icc 0 A) ⊆ Hbar := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      show 0 ≤ (dilC α⁻¹ δ v + (β : ℂ)).im
      simp only [dilC, inv_inv, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      exact mul_nonneg hα.le (hδH _ hv.1)
    have hτH : loewnerTip V '' Icc 0 u ⊆ Hbar := by
      rintro _ ⟨v, hv, rfl⟩
      exact (hη.extendFrom_shift_tip hW hW0 hT hv.1).1
    have hinter : loewnerTip V '' Icc 0 u ∩ H = (fun z : ℂ => z + β) '' (ζ '' Icc 0 A) ∩ H :=
      Subset.antisymm (inter_H_subset_of_image hη hW hW0 hT hBH hAu.symm.subset)
        (inter_H_subset_of_image hη hW hW0 hT hτH hAu.subset)
    have hfill : fwdHull V u = (fun z : ℂ => z + β) '' fillH (ζ '' Icc 0 A) := by
      rw [hη.fwdHull_shift_eq hW hW0 hT hu, fillH_eq_of_inter_H hBc hinter,
        Restart.fillH_image_add_real]
    have hfill' : fwdHull V' u = fillH (ζ '' Icc 0 A) := by
      rw [hV'def, ConformalImageFull.fwdHull_add_const, hfill, image_image]
      simp only [Complex.ofReal_neg, add_neg_cancel_right, image_id']
    have hcap : capClock ζ A = u := by
      show ConformalImage.hcapSet (fillH (ζ '' Icc 0 A)) / 2 = u
      rw [← hfill', InteractingSLE.ZhanGT4.A1Ref.hcapSet_fwdHull hV' hu]
      ring
    rw [hcap]
    exact hfill'
  obtain ⟨W₁, hW₁, hW₁0, -, -, -, hK₁⟩ := hζ.localDriver 1 one_pos
  have hpos : 0 < capClock ζ 1 := by
    have := hζ.strictMonoOn_capClock (le_refl (0 : ℝ)) (zero_le_one' ℝ) one_pos
    rwa [hζ.capClock_zero] at this
  have hsmall : ∀ s ∈ Ioc (0 : ℝ) (capClock ζ 1), fwdHull W₁ s = fwdHull V' s := fun s hs => by
    have hlt : ENNReal.ofReal s < capLife ζ :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) (hζ.ofReal_capClock_lt zero_le_one)
    obtain ⟨h0, hcs⟩ := hζ.capInv_spec hs.1.le hlt
    have hle := hζ.capInv_le zero_le_one hs.1.le hs.2
    rw [← hcs, (hK₁ _ ⟨h0, hle⟩).2, hK _ h0]
  have h := InteractingSLE.Supp8.GB6.RelDrv.eq_zero_of_fwdHull_eq_small hW₁ hV' hW₁0 hpos hsmall
  simp only [hV'def, hV0, zero_add, neg_eq_zero] at h
  exact h

/-! ### Item (b): the tail of the cut is the restarted curve, as sets -/

open IGBlueprint.Lib.N4_3Rep in
/-- Initial pieces of the constant-speed parametrization of a raw curve. -/
theorem image_run_ofRaw {p : RawCurve} (hL : 0 < Curve.clock p 1) (s : unitInterval) :
    (Curve.ofRaw p).run '' Icc 0 (Phi p s : ℝ) = (fun t : unitInterval => p t) '' Iic s := by
  ext q
  constructor
  · rintro ⟨r, ⟨hr0, hr⟩, rfl⟩
    have hrI : r ∈ unitInterval := ⟨hr0, hr.trans (Phi p s).2.2⟩
    obtain ⟨t, ht⟩ := Phi_surj p hL ⟨r, hrI⟩
    have hrun : (Curve.ofRaw p).run r = (Curve.ofRaw p).rep ⟨r, hrI⟩ :=
      N1_2.run_eq_rep _ ⟨r, hrI⟩
    rcases le_total t s with hts | hst
    · refine ⟨t, hts, ?_⟩
      show p t = _
      rw [hrun, ← ht, rep_ofRaw_Phi hL]
    · have hle : (⟨r, hrI⟩ : unitInterval) ≤ Phi p s := hr
      have hPs : Phi p s = ⟨r, hrI⟩ := le_antisymm (ht ▸ Phi_mono p hst) hle
      refine ⟨s, le_refl s, ?_⟩
      show p s = _
      rw [hrun, ← hPs, rep_ofRaw_Phi hL]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Phi p t, ⟨(Phi p t).2.1, Phi_mono p ht⟩, ?_⟩
    show _ = p t
    rw [N1_2.run_eq_rep, rep_ofRaw_Phi hL]

/-- The suffix raw curve on an initial piece. -/
theorem image_sufRaw (c : Curve) (τ s : unitInterval) (hτ1 : (τ : ℝ) < 1) :
    (fun t : unitInterval => sufRaw c.rep τ t) '' Iic s =
      c.run '' Icc (τ : ℝ) (τ + (1 - τ) * s) := by
  have h1τ : 0 < 1 - (τ : ℝ) := by linarith
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hts : (t : ℝ) ≤ s := ht
    refine ⟨τ + (1 - τ) * t, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [t.2.1]
    · nlinarith
    · show c.run _ = c.rep (sufI τ t)
      rw [← N1_2.run_eq_rep]
      rfl
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
    have ht0 : 0 ≤ (r - τ) / (1 - τ) := div_nonneg (by linarith) h1τ.le
    have hts : (r - τ) / (1 - τ) ≤ s := by
      rw [div_le_iff₀ h1τ]
      linarith
    have ht1 : (r - τ) / (1 - τ) ≤ 1 := hts.trans s.2.2
    refine ⟨⟨(r - τ) / (1 - τ), ht0, ht1⟩, hts, ?_⟩
    have hrI : r ∈ unitInterval := ⟨le_trans τ.2.1 h1, le_trans h2 (by nlinarith [s.2.2])⟩
    have e : sufI τ ⟨(r - τ) / (1 - τ), ht0, ht1⟩ = ⟨r, hrI⟩ := Subtype.ext (by
      show (τ : ℝ) + (1 - τ) * ((r - τ) / (1 - τ)) = r
      field_simp
      ring)
    show c.rep (sufI τ _) = c.run r
    rw [e]
    exact (N1_2.run_eq_rep c ⟨r, hrI⟩).symm

/-- A piece of a good chord in the stretched chart. -/
theorem image_run_Icc {c : Curve} (hfirst : c.times pole = {1}) {τ ρ : ℝ} (hτ0 : 0 ≤ τ)
    (hτρ : τ ≤ ρ) (hρ1 : ρ < 1) :
    c.run '' Icc τ ρ = pt '' (cf c '' Icc (τ / (1 - τ)) (ρ / (1 - ρ))) := by
  have hτ1 : τ < 1 := lt_of_le_of_lt hτρ hρ1
  have h1τ : 0 < 1 - τ := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [image_image]
  ext q
  constructor
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
    have hr1 : r < 1 := lt_of_le_of_lt h2 hρ1
    have h1r : 0 < 1 - r := by linarith
    have hu0 : 0 ≤ r / (1 - r) := div_nonneg (hτ0.trans h1) h1r.le
    refine ⟨r / (1 - r), ⟨?_, ?_⟩, ?_⟩
    · exact (stretch_le_iff (div_nonneg hτ0 h1τ.le) hr1).1 (by rw [stretch_inv hτ1]; exact h1)
    · exact (stretch_le_iff hu0 hρ1).1 (by rw [stretch_inv hr1]; exact h2)
    · show pt (value (c.run (r / (1 - r) / (1 + r / (1 - r))))) = c.run r
      rw [stretch_inv hr1]
      exact pt_value_run hfirst ⟨hτ0.trans h1, hr1⟩
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    have hu0 : 0 ≤ u := (div_nonneg hτ0 h1τ.le).trans h1
    refine ⟨u / (1 + u), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ (by linarith)]
      have := (div_le_iff₀ h1τ).1 h1
      nlinarith
    · exact (stretch_le_iff hu0 hρ1).2 h2
    · exact (pt_value_run hfirst (stretch_mem hu0)).symm

/-- A piece of a driven curve of infinite capacity lifetime in capacity time. -/
theorem image_trR_Icc (hγ : IsDrivenCurve γ) (hL : capLife γ = ⊤) {R R' : ℝ} (hR : 0 ≤ R)
    (hRR : R ≤ R') :
    γ '' Icc R R' = trR γ '' Icc (capClock γ R) (capClock γ R') := by
  have hR' : 0 ≤ R' := hR.trans hRR
  have hmono := hγ.strictMonoOn_capClock.monotoneOn
  ext z
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    have hu0 : 0 ≤ u := hR.trans h1
    refine ⟨capClock γ u, ⟨hmono hR hu0 h1, hmono hu0 hR' h2⟩, ?_⟩
    simp only [trR, hγ.capInv_eq hu0]
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    have hc0 : 0 ≤ capClock γ R := hγ.capClock_nonneg hR
    have ht0 : 0 ≤ t := hc0.trans h1
    refine ⟨capInv γ t, ⟨?_, ?_⟩, rfl⟩
    · rcases h1.lt_or_eq with h | h
      · have := hγ.capInv_lt_capInv hc0 h (lt_capLife_top hL t)
        rw [hγ.capInv_eq hR] at this
        exact this.le
      · rw [← h, hγ.capInv_eq hR]
    · rcases h2.lt_or_eq with h | h
      · have := hγ.capInv_lt_capInv ht0 h (lt_capLife_top hL _)
        rw [hγ.capInv_eq hR'] at this
        exact this.le
      · rw [h, hγ.capInv_eq hR']

/-- The restarted curve on an initial piece, through the chart. -/
theorem image_restart {x d : Curve} {f : SphereMap} {α b : ℝ}
    (hf : ∀ w : ℂ, 0 ≤ w.im → f (pt w) = pt (invExt (Kx x) (α * w + b)))
    (hd : IsChord half (pt 0) pole d) (hdf : d.times pole = {1}) {A : ℝ} (hA : 0 ≤ A) :
    pt '' (invExt (Kx x) '' ((fun z => (α : ℂ) * z + b) '' (cf d '' Icc 0 A))) =
      (fun s => f (d.run s)) '' Icc 0 (A / (1 + A)) := by
  rw [image_cf d hA, image_image, image_image, image_image]
  refine image_congr fun s hs => ?_
  have hs1 : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_lt hs.2 (stretch_mem hA).2⟩
  have hpt := pt_value_run hdf hs1
  have him : 0 ≤ (vrun d s).im := by
    have hmem : d.run s ∈ closure half := hd.2.2 ⟨s, ⟨hs1.1, hs1.2.le⟩, rfl⟩
    rw [← hpt] at hmem
    exact mem_closure_half hmem
  show pt (invExt (Kx x) ((α : ℂ) * vrun d s + b)) = f (d.run s)
  rw [← hpt]
  exact (hf _ him).symm

open IGBlueprint.Lib.N4_3Rep in
/-- **The image hypothesis at the cut.** If the tail `c.part τ 1` is the restarted chord `d` read
through the chart `w ↦ invExt (Kx x) (α w + b)`, then each initial piece of the restarted chord is
mapped onto a piece `η([T, T + u])` of the trace after the capacity `T` of the cut. -/
theorem tail_image {c d : Curve} (hc : IsChord half (pt 0) pole c) (hfirst : c.times pole = {1})
    (hcd : IsDrivenCurve (cf c)) (hcL : capLife (cf c) = ⊤) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hd : IsChord half (pt 0) pole d) (hdf : d.times pole = {1}) {f : SphereMap} {α b : ℝ}
    (hf : ∀ w : ℂ, 0 ≤ w.im → f (pt w) = pt (invExt (Kx (c.part 0 τ)) (α * w + b)))
    (hfp : f pole = pole) (hfc : ContinuousOn f (closure half)) (htail : c.part τ 1 = d.map f)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ u, 0 ≤ u ∧ invExt (Kx (c.part 0 τ)) '' ((fun z => (α : ℂ) * z + b) '' (cf d '' Icc 0 A)) =
      trR (cf c) '' Icc (capClock (cf c) (τ / (1 - τ))) (capClock (cf c) (τ / (1 - τ)) + u) := by
  set K := Kx (c.part 0 τ) with hKdef
  have h1τ : 0 < 1 - τ := by linarith
  set a := A / (1 + A) with hadef
  have ha := stretch_mem hA
  set aI : unitInterval := ⟨a, ha.1, ha.2.le⟩ with haI
  -- the restarted chord as a raw curve
  have hdcl : ∀ s : unitInterval, d.rep s ∈ closure half := fun s =>
    hd.2.2 ⟨s, s.2, N1_2.run_eq_rep d s⟩
  let pF : RawCurve := ⟨fun s => f (d.rep s), hfc.comp_continuous d.rep.continuous hdcl⟩
  have hpF : ∀ s, pF s = f (d.rep s) := fun _ => rfl
  have hy : d.map f = Curve.ofRaw pF := by
    show Curve.ofFun (f ∘ d.run) = _
    exact N1_2.ofFun_eq_ofRaw fun u => by
      show f (d.rep u) = f (d.run u)
      rw [N1_2.run_eq_rep]
  have hd1 : d.rep 1 = pole := by rw [← N1_2.run_eq_rep]; exact hd.2.1
  have hd0 : d.rep 0 = pt 0 := by rw [← N1_2.run_eq_rep]; exact hd.1
  have hpF1 : pF 1 = pole := by rw [hpF, hd1, hfp]
  have hpF0 : pF 0 ≠ pole := by
    rw [hpF, hd0, show (pt 0 : Sph) = pt ((0 : ℂ)) from rfl, hf 0 (le_refl _)]
    exact OnePoint.coe_ne_infty _
  have hLF : 0 < Curve.clock pF 1 := by
    rcases (clock_nonneg pF 1).lt_or_eq with h | h
    · exact h
    · exfalso
      have := eq_of_clock_eq pF (show (0 : unitInterval) ≤ 1 from zero_le_one) (by rw [clock_zero, h])
      rw [hpF1] at this
      exact hpF0 this
  -- the tail as a raw suffix
  set τI : unitInterval := ⟨τ, hτ0.le, hτ1.le⟩ with hτI
  set p' := sufRaw c.rep τI with hp'def
  have hy' : c.part τ 1 = Curve.ofRaw p' := part_suffix c τI
  have hsuf1 : sufI τI 1 = 1 := Subtype.ext (by show τ + (1 - τ) * 1 = 1; ring)
  have hp'1 : p' 1 = pole := by
    show c.rep (sufI τI 1) = pole
    rw [hsuf1, ← N1_2.run_eq_rep]
    exact hc.2.1
  have hp'0 : p' 0 ≠ pole := by
    show c.rep (sufI τI 0) ≠ pole
    rw [← N1_2.run_eq_rep]
    refine run_ne_pole_of hfirst ⟨(sufI τI 0).2.1, ?_⟩
    show τ + (1 - τ) * 0 < 1
    linarith
  have hL' : 0 < Curve.clock p' 1 := by
    rcases (clock_nonneg p' 1).lt_or_eq with h | h
    · exact h
    · exfalso
      have := eq_of_clock_eq p' (show (0 : unitInterval) ≤ 1 from zero_le_one) (by rw [clock_zero, h])
      rw [hp'1] at this
      exact hp'0 this
  obtain ⟨s', hs'⟩ := Phi_surj p' hL' (Phi pF aI)
  have hE : (fun t : unitInterval => pF t) '' Iic aI = (fun t : unitInterval => p' t) '' Iic s' := by
    rw [← image_run_ofRaw hLF aI, ← image_run_ofRaw hL' s', hs', ← hy, ← hy', htail]
  -- the left side
  have hLHS : (fun t : unitInterval => pF t) '' Iic aI =
      pt '' (invExt K '' ((fun z => (α : ℂ) * z + b) '' (cf d '' Icc 0 A))) := by
    rw [hKdef, image_restart hf hd hdf hA]
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨t.2.1, ht⟩, by show f (d.run t) = f (d.rep t); rw [N1_2.run_eq_rep]⟩
    · rintro ⟨r, ⟨h0, hr⟩, rfl⟩
      have hrI : r ∈ unitInterval := ⟨h0, hr.trans ha.2.le⟩
      exact ⟨⟨r, hrI⟩, hr, by
        show f (d.rep ⟨r, hrI⟩) = f (d.run r)
        rw [← N1_2.run_eq_rep d ⟨r, hrI⟩]⟩
  -- the right side
  set ρ : ℝ := τ + (1 - τ) * s' with hρdef
  have hRHS : (fun t : unitInterval => p' t) '' Iic s' = c.run '' Icc τ ρ :=
    image_sufRaw c τI s' hτ1
  have hτρ : τ ≤ ρ := by nlinarith [s'.2.1]
  have hρ1 : ρ < 1 := by
    rcases lt_or_eq_of_le (show ρ ≤ 1 by nlinarith [s'.2.2]) with h | h
    · exact h
    · exfalso
      have hmem : c.run 1 ∈ c.run '' Icc τ ρ := ⟨1, ⟨hτ1.le, h.ge⟩, rfl⟩
      rw [← hRHS, ← hE, hLHS, show c.run 1 = pole from hc.2.1] at hmem
      obtain ⟨_, -, hq⟩ := hmem
      exact OnePoint.coe_ne_infty _ hq
  have hR0 : 0 ≤ τ / (1 - τ) := div_nonneg hτ0.le h1τ.le
  have hRR : τ / (1 - τ) ≤ ρ / (1 - ρ) :=
    (stretch_le_iff hR0 hρ1).1 (by rw [stretch_inv hτ1]; exact hτρ)
  have hfin : pt '' (invExt K '' ((fun z => (α : ℂ) * z + b) '' (cf d '' Icc 0 A))) =
      pt '' (trR (cf c) '' Icc (capClock (cf c) (τ / (1 - τ))) (capClock (cf c) (ρ / (1 - ρ)))) := by
    rw [← hLHS, hE, hRHS, image_run_Icc hfirst hτ0.le hτρ hρ1, image_trR_Icc hcd hcL hR0 hRR]
  refine ⟨capClock (cf c) (ρ / (1 - ρ)) - capClock (cf c) (τ / (1 - τ)), ?_, ?_⟩
  · exact sub_nonneg.2 (hcd.strictMonoOn_capClock.monotoneOn hR0 (hR0.trans hRR) hRR)
  · rw [add_sub_cancel]
    exact (Set.image_injective.2 fun z w h => OnePoint.coe_injective h) hfin

/-- **The image hypothesis of `segDrv_of_tail` at the cut, with the shift `b − W_T`.** -/
theorem tail_image_shift {c d : Curve} (hc : IsChord half (pt 0) pole c)
    (hfirst : c.times pole = {1}) (hcd : IsDrivenCurve (cf c)) (hcL : capLife (cf c) = ⊤) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hd : IsChord half (pt 0) pole d) (hdf : d.times pole = {1})
    {f : SphereMap} {α b : ℝ} (hα : 0 < α)
    (hf : ∀ w : ℂ, 0 ≤ w.im → f (pt w) = pt (invExt (Kx (c.part 0 τ)) (α * w + b)))
    (hfp : f pole = pole) (hfc : ContinuousOn f (closure half)) (htail : c.part τ 1 = d.map f)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ u, 0 ≤ u ∧ extendFrom H (fwdMapInv (drvR (cf c)) (capClock (cf c) (τ / (1 - τ)))) ''
      ((fun z => (α : ℂ) * z + (b - drvR (cf c) (capClock (cf c) (τ / (1 - τ)))  : ℝ)) ''
        (cf d '' Icc 0 A)) =
      trR (cf c) '' Icc (capClock (cf c) (τ / (1 - τ))) (capClock (cf c) (τ / (1 - τ)) + u) := by
  obtain ⟨u, hu, h⟩ := tail_image hc hfirst hcd hcL hτ0 hτ1 hd hdf hf hfp hfc htail hA
  refine ⟨u, hu, ?_⟩
  rw [← h, image_image, image_image, image_image, image_image]
  refine image_congr fun v hv => ?_
  have hH : cf d v ∈ Hbar := (cf_props hd hdf).2.2.1 hv.1
  have hm : (α : ℂ) * cf d v + b ∈ Hbar := by
    show 0 ≤ ((α : ℂ) * cf d v + b).im
    rw [im_aff]
    exact mul_nonneg hα.le hH
  rw [invExt_Kx_eq hc hfirst hcd hcL hτ0 hτ1 hm]
  congr 1
  push_cast
  ring

/-- **Items (a) and (b): the link to the stop.** Let `c` be a good driven chord of infinite capacity
lifetime, cut at curve time `τ ∈ (0, 1)` at capacity `T`, with canonical driver `W`, and let its
tail be the driven restarted chord `d` read through the restart chart `w ↦ invExt (Kx x) (α w + b)`.
Then `b = W_T`, and the canonical driver of `d` is `(W_{T + α² s} − W_T) / α`. -/
theorem tail_link {c d : Curve} (hc : IsChord half (pt 0) pole c) (hfirst : c.times pole = {1})
    (hcd : IsDrivenCurve (cf c)) (hcL : capLife (cf c) = ⊤) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hd : IsChord half (pt 0) pole d) (hdf : d.times pole = {1}) (hdd : IsDrivenCurve (cf d))
    (hdL : capLife (cf d) = ⊤) {f : SphereMap} {α b : ℝ} (hα : 0 < α)
    (hf : ∀ w : ℂ, 0 ≤ w.im → f (pt w) = pt (invExt (Kx (c.part 0 τ)) (α * w + b)))
    (hfp : f pole = pole) (hfc : ContinuousOn f (closure half)) (htail : c.part τ 1 = d.map f) :
    b = drvR (cf c) (capClock (cf c) (τ / (1 - τ))) ∧
      ∀ s, 0 ≤ s → segDrv (cf d) s =
        (drvR (cf c) (capClock (cf c) (τ / (1 - τ)) + α ^ 2 * s) -
          drvR (cf c) (capClock (cf c) (τ / (1 - τ)))) / α := by
  set T := capClock (cf c) (τ / (1 - τ)) with hTdef
  have hR0 : 0 ≤ τ / (1 - τ) := div_nonneg hτ0.le (by linarith)
  have hT : 0 ≤ T := hcd.capClock_nonneg hR0
  have hη := isLoewnerTrace_trR hcd hcL
  have hW := continuous_drvR hcd hcL
  have hW0 := drvR_zero hcd
  have hδH : ∀ u, 0 ≤ u → cf d u ∈ Hbar := fun u hu => (cf_props hd hdf).2.2.1 hu
  have himg := fun A (hA : 0 ≤ A) =>
    tail_image_shift hc hfirst hcd hcL hτ0 hτ1 hd hdf hα hf hfp hfc htail hA
  have hβ : b - drvR (cf c) T = 0 := shift_eq_zero_of_tail hη hW hW0 hT hdd hδH hα himg
  refine ⟨by linarith, fun s hs => ?_⟩
  refine segDrv_of_tail hη hW hW0 hT hdd hdL hδH hα (fun A hA => ?_) hs
  obtain ⟨u, hu, h⟩ := himg A hA
  refine ⟨u, hu, ?_⟩
  rw [← h, hβ]
  congr 2
  funext z
  simp

/-! ### Item (c): the restarted mark -/

/-- The prefix in the value chart is the stretched curve up to the stretched cut time. -/
theorem image_zx_part (c : Curve) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    zx (c.part 0 τ) '' Icc 0 1 = cf c '' Icc 0 (τ / (1 - τ)) := by
  have hτ : τ ∈ unitInterval := ⟨hτ0.le, hτ1.le⟩
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hts : τ * s < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hτ0.le hs.2) hτ1
    have hts0 : 0 ≤ τ * s := mul_nonneg hτ0.le hs.1
    refine ⟨τ * s / (1 - τ * s), ⟨div_nonneg hts0 (by linarith), ?_⟩, ?_⟩
    · have h1 : τ * s / (1 - τ * s) / (1 + τ * s / (1 - τ * s)) ≤ τ := by
        rw [stretch_inv hts]
        exact mul_le_of_le_one_right hτ0.le hs.2
      exact (stretch_le_iff (div_nonneg hts0 (by linarith)) hτ1).1 h1
    · show value (c.run _) = value ((c.part 0 τ).run s)
      rw [stretch_inv hts, part_run c hτ hs]
  · rintro ⟨u, hu, rfl⟩
    have hle : u / (1 + u) ≤ τ := (stretch_le_iff hu.1 hτ1).2 hu.2
    have h0 : 0 ≤ u / (1 + u) := (stretch_mem hu.1).1
    refine ⟨u / (1 + u) / τ, ⟨div_nonneg h0 hτ0.le, (div_le_one hτ0).2 hle⟩, ?_⟩
    show value ((c.part 0 τ).run _) = value (c.run _)
    rw [part_run c hτ ⟨div_nonneg h0 hτ0.le, (div_le_one hτ0).2 hle⟩,
      mul_div_cancel₀ _ hτ0.ne']

open MartChar.RealFlow in
/-- **Item (c): the restarted mark.** If the restart chart `w ↦ invExt (Kx x) (α w + W_T)` of the
cut `x = c.part 0 τ` carries the mark `m₀` to `v` (the content of `CarriesMark`, with the
extreme `m = sup ({m₀} ∪ (realTrace x ∩ [0, ∞)))`), then `α v` is the centred image
`V_T − W_T` of `m₀` under the real Loewner flow of the canonical driver. -/
theorem mark_restart {c : Curve} (hc : IsChord half (pt 0) pole c) (hfirst : c.times pole = {1})
    (hcd : IsDrivenCurve (cf c)) (hcL : capLife (cf c) = ⊤) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {m₀ : ℝ} (hm₀ : 0 ≤ m₀) {f : SphereMap} {α v : ℝ} (hα : 0 < α)
    (hf : ∀ w : ℂ, 0 ≤ w.im → f (pt w) = pt (invExt (Kx (c.part 0 τ)) (α * w +
      drvR (cf c) (capClock (cf c) (τ / (1 - τ))))))
    (hfv : f (realPt v) = realPt (sSup (insert m₀ ((c.part 0 τ).realTrace ∩ Ici 0))))
    (hbij : MapsTo (f ∘ realPt) (Ioi v)
      (realPt '' Ioi (sSup (insert m₀ ((c.part 0 τ).realTrace ∩ Ici 0))))) :
    α * v = rightImg (drvR (cf c)) m₀ (capClock (cf c) (τ / (1 - τ))) -
      drvR (cf c) (capClock (cf c) (τ / (1 - τ))) := by
  set x := c.part 0 τ with hxdef
  set T := capClock (cf c) (τ / (1 - τ)) with hTdef
  set W := drvR (cf c) with hWdef
  set F := zx x '' Icc 0 1 with hFdef
  have hR0 : 0 ≤ τ / (1 - τ) := div_nonneg hτ0.le (by linarith)
  have hT : 0 ≤ T := hcd.capClock_nonneg hR0
  have hη := isLoewnerTrace_trR hcd hcL
  have hW : Continuous W := continuous_drvR hcd hcL
  have hW0 : W 0 = 0 := drvR_zero hcd
  have hx : Pre x := pre_part hc hfirst hτ0.le hτ1
  have hKF : Kx x = fillH F := rfl
  have hK : Kx x = fwdHull W T := Kx_eq_fwdHull hc hfirst hcd hcL hτ0 hτ1
  have hFc : IsCompact F := isCompact_Icc.image_of_continuousOn hx.cont
  have hFT : F = trR (cf c) '' Icc 0 T := by
    rw [hFdef, hxdef, image_zx_part c hτ0 hτ1, image_trR_Icc hcd hcL le_rfl hR0, hcd.capClock_zero]
  set m := sSup (insert m₀ (x.realTrace ∩ Ici 0)) with hmdef
  -- the real points of the prefix
  have hRT : x.realTrace ∩ Ici 0 = {r : ℝ | (r : ℂ) ∈ F} ∩ Ici 0 := by
    ext r
    simp only [mem_inter_iff, mem_setOf_eq]
    refine and_congr_left fun _ => ?_
    show realPt r ∈ x.trace ↔ _
    rw [hx.trace_eq]
    constructor
    · rintro ⟨z, hz, hzr⟩
      have : z = (r : ℂ) := OnePoint.coe_injective hzr
      rwa [← this]
    · intro h
      exact ⟨r, h, rfl⟩
  obtain ⟨Rb, hRb⟩ := hFc.isBounded.subset_closedBall 0
  have hbddS : BddAbove ({r : ℝ | (r : ℂ) ∈ F} ∩ Ici 0) := by
    refine ⟨Rb, fun r hr => ?_⟩
    have h2 := hRb hr.1
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h2
    exact (le_abs_self r).trans h2
  have hbdd : BddAbove (insert m₀ (x.realTrace ∩ Ici 0)) := by
    rw [hRT]
    exact hbddS.insert m₀
  have hm₀m : m₀ ≤ m := le_csSup hbdd (mem_insert _ _)
  have hreal : ∀ r : ℝ, (r : ℂ) ∈ F → 0 ≤ r → r ≤ m := fun r hr hr0 =>
    le_csSup hbdd (mem_insert_of_mem _ (by rw [hRT]; exact ⟨hr, hr0⟩))
  -- right of `m` the real points are off the closed hull, hence alive
  have hfree : ∀ r : ℝ, m < r → (r : ℂ) ∉ closure (fwdHull W T) := fun r hr => by
    rw [← hK, hKF]
    refine Sec7.Lemma76Exit.notMem_closure_fillH_of_ray hFc
      (isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn)
      (Sec7.Lemma76Exit.not_isBounded_ofReal_Ioi m) ?_ ⟨r, hr, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨by simp, fun hyF => ?_⟩
    have hy' : m < y := hy
    have := hreal y hyF (hm₀.trans (hm₀m.trans hy'.le))
    exact absurd hy' (not_lt.2 this)
  have halive : ∀ r : ℝ, m < r → Alive W r T := fun r hr =>
    Theorem14.GW2Bh.alive_of_notMem_closure_fwdHull hW hW0 hT (by linarith) (hfree r hr)
  have hB := hη.hasBdryLimits hW hW0 hT
  have hflow : ∀ y r : ℝ, m < r → extendFrom H (fwdMapInv W T) y = r →
      y = gImg W r T - W T := fun y r hr hy => by
    have h := WangWu.eq_of_extendFrom_eq_of_isForwardSol hW hW0 hT
      (WangWu.isForwardSol_of_alive hW (halive r hr)) hη (show (0 : ℝ) ≤ (y : ℂ).im by simp) hy
    have h' : y = cflow W r T := Complex.ofReal_injective h
    rw [h', gImg]
    ring
  -- the chart on real points
  have hfreal : ∀ w : ℝ, f (realPt w) = pt (extendFrom H (fwdMapInv W T) ((α * w : ℝ) : ℂ)) :=
    fun w => by
      have hm : (α : ℂ) * (w : ℂ) + (W T : ℂ) ∈ Hbar := by
        show (0 : ℝ) ≤ _
        simp
      rw [show realPt w = pt (w : ℂ) from rfl, hf (w : ℂ) (by simp),
        invExt_Kx_eq hc hfirst hcd hcL hτ0 hτ1 hm]
      congr 2
      push_cast
      ring
  have hmv : extendFrom H (fwdMapInv W T) ((α * v : ℝ) : ℂ) = (m : ℂ) := by
    have h := hfv
    rw [hfreal] at h
    exact OnePoint.coe_injective h
  have h1 : α * v ≤ rightImg W m T - W T :=
    ZhanGT4.A2X.P3.le_rightImg_sub_of_extendFrom_eq_real hW hW0 hT hB le_rfl hmv
  have h2 : rightImg W m T - W T ≤ α * v := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    set w := v + ε / (2 * α) with hwdef
    have hw : w ∈ Ioi v := by
      show v < v + ε / (2 * α)
      have : 0 < ε / (2 * α) := div_pos hε (by linarith)
      linarith
    obtain ⟨r, hr, hrw⟩ := hbij hw
    have hFw : extendFrom H (fwdMapInv W T) ((α * w : ℝ) : ℂ) = (r : ℂ) := by
      have h := hrw
      rw [show (f ∘ realPt) w = f (realPt w) from rfl, hfreal] at h
      exact (OnePoint.coe_injective h).symm
    have heq := hflow (α * w) r hr hFw
    have hle := rightImg_le_gImg hW hT hr (halive r hr)
    have hαw : α * w = α * v + ε / 2 := by
      rw [hwdef, mul_add, mul_div_assoc', mul_comm 2 α, mul_div_mul_left _ _ hα.ne']
    linarith
  have h3 : rightImg W m₀ T = rightImg W m T := by
    rcases hm₀m.lt_or_eq with hlt | heq
    · -- `m` is a real point of the prefix
      have hne : ({r : ℝ | (r : ℂ) ∈ F} ∩ Ici 0).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have : m = m₀ := by
          rw [hmdef, hRT, hemp, insert_empty_eq, csSup_singleton]
        linarith
      have hcl : IsClosed ({r : ℝ | (r : ℂ) ∈ F} ∩ Ici 0) :=
        (hFc.isClosed.preimage Complex.continuous_ofReal).inter isClosed_Ici
      have hmS : m ∈ {r : ℝ | (r : ℂ) ∈ F} ∩ Ici 0 := by
        have e : m = max m₀ (sSup ({r : ℝ | (r : ℂ) ∈ F} ∩ Ici 0)) := by
          rw [hmdef, hRT, csSup_insert hbddS hne]
        have hmax : m = sSup ({r : ℝ | (r : ℂ) ∈ F} ∩ Ici 0) := by
          rcases le_total m₀ (sSup ({r : ℝ | (r : ℂ) ∈ F} ∩ Ici 0)) with h | h
          · rw [e, max_eq_right h]
          · rw [max_eq_left h] at e
            linarith
        rw [hmax]
        exact hcl.csSup_mem hne hbddS
      obtain ⟨t, ht, htm⟩ : (m : ℂ) ∈ trR (cf c) '' Icc 0 T := hFT ▸ hmS.1
      have ht0 : 0 < t := by
        rcases ht.1.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [← h, hη.1] at htm
          have : m = 0 := by exact_mod_cast htm.symm
          linarith
      have hmK : (m : ℂ) ∈ closure (fwdHull W T) := by
        rw [← htm]
        exact closure_mono (ZhanGT4.A2Part2.fwdHull_subset_of_le ht.2)
          (Supp8.Q3Kernel.trace_mem_closure_fwdHull hη hW hW0 ht0)
      have hdead : ¬ Alive W m T := fun ha =>
        RealContact.Term.notMem_closure_fwdHull_of_alive hW hT
          ⟨_, WangWu.isForwardSol_of_alive hW ha⟩ hmK
      unfold rightImg
      congr 1
      ext g
      constructor
      · rintro ⟨y, hy, hya, rfl⟩
        refine ⟨y, ?_, hya, rfl⟩
        by_contra hle
        push Not at hle
        exact hdead (hya.of_le hW hle hT)
      · rintro ⟨y, hy, hya, rfl⟩
        exact ⟨y, hlt.trans hy, hya, rfl⟩
    · rw [heq]
  rw [h3]
  exact le_antisymm h1 h2

/-! ### Item 1 in the stage chart -/

open MartChar.RealFlow in
/-- **The link to the stop, in the stage chart.** Let `c, d ∈ E` be good driven chords of infinite
capacity lifetime, `c` cut at curve time `τ ∈ (0, 1)` at capacity `T`, and let the tail
`c.part τ 1` be `d` read through a restart chart `f` with `f(w) = invExt (Kx x) (α w + b)` that
carries the mark `m₀ ≥ 0` to `v`. Then the stage driver of `d` is the shifted, scaled stage driver of
`c` (the hypothesis `hWd` of `N1_1TailClock`), and `v = X_T / α` with `X = VE − WE`. -/
theorem tail_stage {E : Set Curve} {c d : Curve} (hcE : c ∈ E) (hdE : d ∈ E) (hc : GoodD c)
    (hd : GoodD d) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {f : SphereMap} {α b : ℝ} (hα : 0 < α)
    (hf : ∀ w : ℂ, 0 ≤ w.im → f (pt w) = pt (invExt (Kx (c.part 0 τ)) (α * w + b)))
    (hfp : f pole = pole) (hfc : ContinuousOn f (closure half)) (htail : c.part τ 1 = d.map f)
    {m₀ v : ℝ} (hm₀ : 0 ≤ m₀)
    (hfv : f (realPt v) = realPt (sSup (insert m₀ ((c.part 0 τ).realTrace ∩ Ici 0))))
    (hmaps : MapsTo (f ∘ realPt) (Ioi v)
      (realPt '' Ioi (sSup (insert m₀ ((c.part 0 τ).realTrace ∩ Ici 0))))) :
    (∀ s : ℝ, 0 ≤ s → WE E d s.toNNReal =
      shiftScale (fun r : ℝ => WE E c r.toNNReal) (capClock (cf c) (τ / (1 - τ))) α s) ∧
    v = (VE E m₀ c (capClock (cf c) (τ / (1 - τ))).toNNReal -
      WE E c (capClock (cf c) (τ / (1 - τ))).toNNReal) / α := by
  obtain ⟨⟨hch, -, hcf⟩, hcd, hcL⟩ := hc
  obtain ⟨⟨hdh, -, hdf⟩, hdd, hdL⟩ := hd
  set T := capClock (cf c) (τ / (1 - τ)) with hTdef
  have hR0 : 0 ≤ τ / (1 - τ) := div_nonneg hτ0.le (by linarith)
  have hT : 0 ≤ T := hcd.capClock_nonneg hR0
  obtain ⟨hb, hdrv⟩ := tail_link hch hcf hcd hcL hτ0 hτ1 hdh hdf hdd hdL hα hf hfp hfc htail
  have hWc : (fun r : ℝ => WE E c r.toNNReal) = drvR (cf c) := by
    funext r
    rw [WE_eq hcE hcd hcL]
    rfl
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [WE_eq hdE hdd hdL, hWc, shiftScale]
    show segDrv (cf d) ((s.toNNReal : ℝ)) = _
    rw [Real.coe_toNNReal _ hs]
    exact hdrv s hs
  · have hf' : ∀ w : ℂ, 0 ≤ w.im → f (pt w) =
        pt (invExt (Kx (c.part 0 τ)) (α * w + drvR (cf c) T)) := fun w hw => by
      rw [hf w hw, hb]
    have hm := mark_restart hch hcf hcd hcL hτ0 hτ1 hm₀ hα hf' hfv hmaps
    have hV : VE E m₀ c T.toNNReal = rightImg (drvR (cf c)) m₀ T := by
      show rightImg (fun r : ℝ => WE E c r.toNNReal) m₀ ((T.toNNReal : ℝ)) = _
      rw [hWc, Real.coe_toNNReal _ hT]
    have hW : WE E c T.toNNReal = drvR (cf c) T := by
      rw [← hWc]
    rw [hV, hW, ← hm]
    field_simp

end IGBlueprint.Lib.N1_1
