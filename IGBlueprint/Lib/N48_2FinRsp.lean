import IGBlueprint.Lib.N48_2FinMsr

/-!
# Node 48.2: the position and the index of the banks are measurable

`lp`: the second disk, which contains the first point of the list in the domain. `bb_meas`, `al_meas`: the map between the two disks and its argument.
`rsp_meas`: a pair with the property `Rsp` is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (swp prj arl)

/-! ### A pair with the property `Rsp` -/

/-- The point above `t` at the height `1/(j+1)`. -/
def upt (t : ℝ) (j : ℕ) : ℂ := (t : ℂ) + ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I

theorem upt_mem (t : ℝ) (j : ℕ) : upt t j ∈ H := by
  have h : (upt t j).im = 1 / ((j : ℝ) + 1) := by
    unfold upt
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  show 0 < (upt t j).im
  rw [h]; positivity

theorem upt_lim (t : ℝ) : Tendsto (upt t) atTop (𝓝[H] (t : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall (upt_mem t)⟩
  have h1 : Tendsto (fun j : ℕ => ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := (h1.mul_const Complex.I).const_add (t : ℂ)
  rwa [Complex.ofReal_zero, zero_mul, add_zero] at h2

/-- The map `b` is negative at `t`. -/
def Neg (b : ℂ → ℂ) (t : ℝ) : Prop := ∃ e N : ℕ, ∀ j, N ≤ j → (b (upt t j)).re ≤ -(1 / ((e : ℝ) + 1))

theorem neg_iff {b : ℂ → ℂ} {t s : ℝ} (h : Tendsto b (𝓝[H] (t : ℂ)) (𝓝[H] (s : ℂ))) : Neg b t ↔ s < 0 := by
  have h1 : Tendsto (fun j => (b (upt t j)).re) atTop (𝓝 s) := by
    have := (Complex.continuous_re.tendsto (s : ℂ)).comp ((h.mono_right nhdsWithin_le_nhds).comp (upt_lim t))
    exact this
  constructor
  · rintro ⟨e, N, hN⟩
    have h2 : s ≤ -(1 / ((e : ℝ) + 1)) := le_of_tendsto h1 (eventually_atTop.2 ⟨N, hN⟩)
    have : (0 : ℝ) < 1 / ((e : ℝ) + 1) := by positivity
    linarith
  · intro hs
    obtain ⟨e, he⟩ := exists_nat_one_div_lt (show 0 < -s by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (show s < -(1 / ((e : ℝ) + 1)) by linarith)))
    exact ⟨e, N, fun j hj => (hN j hj).le⟩

/-- The position in terms of the rational points. -/
theorem Rsp.pos_eq {b : ℂ → ℂ} {α : ℂ → ℝ} {x y : ℝ} {i : ℤ} {W : ℝ} {n : ℤ} (hb : Along b (Ioo x y)) (h : Rsp b α x y i W n) :
    W = ⨆ r : ℚ, if (r : ℝ) ∈ Ioo x y ∧ Neg b r then (r : ℝ) else x := by
  obtain ⟨p, a, -, -, -, hp⟩ := exists_ivl hb
  have hle : ∀ r : ℚ, (if (r : ℝ) ∈ Ioo x y ∧ Neg b r then (r : ℝ) else x) ≤ W := fun r => by
    split_ifs with hr
    · by_contra hn
      exact absurd ((neg_iff (hp r hr.1).1).1 hr.2) (not_lt.2 ((h.sgn r hr.1 _ (hp r hr.1).1).2 (not_le.1 hn)).le)
    · exact h.mem.1
  have hbd : BddAbove (range fun r : ℚ => if (r : ℝ) ∈ Ioo x y ∧ Neg b r then (r : ℝ) else x) := ⟨W, by rintro _ ⟨r, rfl⟩; exact hle r⟩
  refine le_antisymm (le_of_forall_lt fun t ht => ?_) (ciSup_le hle)
  rcases h.mem.1.eq_or_lt with e | hlt
  · obtain ⟨r, hr⟩ := exists_rat_lt x
    refine lt_of_lt_of_le ?_ (le_ciSup hbd r)
    rw [ite_eq_right fun h' => absurd h'.1.1 (not_lt.2 hr.le), e]; exact ht
  · obtain ⟨r, h1, h2⟩ := exists_rat_btwn (max_lt ht hlt)
    have hr : (r : ℝ) ∈ Ioo x y := ⟨(le_max_right _ _).trans_lt h1, h2.trans_le h.mem.2⟩
    refine lt_of_lt_of_le ((le_max_left _ _).trans_lt h1) ?_
    have h3 := le_ciSup hbd r
    beta_reduce at h3
    rwa [ite_eq_left ⟨hr, (neg_iff (hp r hr).1).2 ((h.sgn r hr _ (hp r hr).1).1 h2)⟩] at h3

theorem aem_ite {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} {T : Set Ω} (hT : NullMeasurableSet T μ) {f g : Ω → E}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) : AEMeasurable (fun ω => if ω ∈ T then f ω else g ω) μ := by
  obtain ⟨t, -, ht, hte⟩ := hT.exists_measurable_superset_ae_eq
  refine ⟨fun ω => if ω ∈ t then hf.mk f ω else hg.mk g ω, Measurable.ite ht hf.measurable_mk hg.measurable_mk, ?_⟩
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk, hte] with ω a b c
  have c' : ω ∈ t ↔ ω ∈ T := iff_of_eq c
  by_cases h : ω ∈ T
  · rw [ite_eq_left h, ite_eq_left (c'.2 h), a]
  · rw [ite_eq_right h, ite_eq_right (c'.not.2 h), b]

/-- **A pair with the property is measurable.** -/
theorem rsp_meas {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {b : Ω → ℂ → ℂ} {α : Ω → ℂ → ℝ} {x y : Ω → ℝ} {i : Ω → ℤ} {W : Ω → ℝ} {n : Ω → ℤ}
    (h : ∀ᵐ ω ∂μ, Rsp (b ω) (α ω) (x ω) (y ω) (i ω) (W ω) (n ω)) (hb : ∀ᵐ ω ∂μ, Along (b ω) (Ioo (x ω) (y ω)))
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (α ω) H) (mb : ∀ w ∈ H, AEMeasurable (fun ω => b ω w) μ) (ma : ∀ w ∈ H, AEMeasurable (fun ω => α ω w) μ)
    (mx : AEMeasurable x μ) (my : AEMeasurable y μ) (mi : AEMeasurable i μ) : AEMeasurable W μ ∧ AEMeasurable n μ := by
  constructor
  · have h1 : ∀ r : ℚ, AEMeasurable (fun ω => if (r : ℝ) ∈ Ioo (x ω) (y ω) ∧ Neg (b ω) r then (r : ℝ) else x ω) μ := fun r => by
      obtain ⟨T, hT⟩ : ∃ T : Set Ω, T = {ω | (r : ℝ) ∈ Ioo (x ω) (y ω) ∧ Neg (b ω) r} := ⟨_, rfl⟩
      have hN : NullMeasurableSet T μ := by
        have e : T = ({ω | x ω < r} ∩ {ω | (r : ℝ) < y ω}) ∩ ⋃ e : ℕ, ⋃ N : ℕ, ⋂ j : ℕ, ⋂ _ : N ≤ j, {ω | (b ω (upt r j)).re ≤ -(1 / ((e : ℝ) + 1))} := by
          rw [hT]; ext ω; simp [Neg, and_assoc]
        rw [e]
        refine ((nullMeasurableSet_lt mx aemeasurable_const).inter (nullMeasurableSet_lt aemeasurable_const my)).inter
          (.iUnion fun e => .iUnion fun N => .iInter fun j => .iInter fun _ => ?_)
        exact nullMeasurableSet_le (Complex.measurable_re.comp_aemeasurable (mb _ (upt_mem r j))) aemeasurable_const
      refine (aem_ite hN (aemeasurable_const (b := (r : ℝ))) mx).congr (ae_of_all _ fun ω => ?_)
      simp only [hT, mem_ofPred_eq]
    have h2 : AEMeasurable (fun ω => ⨆ r : ℚ, if (r : ℝ) ∈ Ioo (x ω) (y ω) ∧ Neg (b ω) r then (r : ℝ) else x ω) μ := AEMeasurable.iSup h1
    exact h2.congr (by filter_upwards [h, hb] with ω h3 h4 using (h3.pos_eq h4).symm)
  · -- the index as a limit
    have hm : AEMeasurable (fun ω => (x ω + y ω) / 2) μ := (mx.add my).div_const 2
    have h1 : AEMeasurable (fun ω => ((n ω : ℤ) : ℝ)) μ := by
      refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun (j : ℕ) ω => if x ω < y ω then (i ω : ℝ) - α ω (upt ((x ω + y ω) / 2) j) / (2 * π) else 0)
        (fun j => ?_) ?_
      · have h2 : AEMeasurable (fun ω => upt ((x ω + y ω) / 2) j) μ := (Complex.measurable_ofReal.comp_aemeasurable hm).add_const _
        have h3 := rnd_val ma h2 (ae_of_all _ fun ω => upt_mem _ j) hc
        obtain ⟨T, hT⟩ : ∃ T : Set Ω, T = {ω | x ω < y ω} := ⟨_, rfl⟩
        have h4 : NullMeasurableSet T μ := hT ▸ nullMeasurableSet_lt mx my
        have h5 := ((measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp_aemeasurable mi).sub (h3.div_const (2 * π))
        refine (aem_ite h4 h5 (aemeasurable_const (b := (0 : ℝ)))).congr (ae_of_all _ fun ω => ?_)
        simp only [hT, mem_ofPred_eq]; rfl
      · filter_upwards [h] with ω h2
        rcases (h2.mem.1.trans h2.mem.2).eq_or_lt with e | hlt
        · simp only [e, lt_irrefl, ite_false, h2.flat e, Int.cast_zero]; exact tendsto_const_nhds
        · simp only [hlt, ite_true]
          have h3 := (h2.trn ((x ω + y ω) / 2) ⟨by linarith, by linarith⟩).comp (upt_lim _)
          have h4 := (h3.div_const (2 * π)).const_sub (i ω : ℝ)
          rw [mul_div_cancel_right₀ _ (by positivity)] at h4
          have e : (i ω : ℝ) - ((i ω - n ω : ℤ) : ℝ) = (n ω : ℝ) := by push_cast; ring
          rw [e] at h4
          exact h4
    have h2 := Int.measurable_floor.comp_aemeasurable h1
    exact h2.congr (ae_of_all _ fun ω => Int.floor_intCast _)

/-! ### The second disk -/

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The first point of the list in the domain. -/
def ix (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : ℕ :=
  sInf {a | q a ∈ points (Dw K G b q L R i m h)}

/-- **The disk of the field with exchanged colors which contains the domain.** -/
def lp (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : Lens :=
  len (dual K) (q (ix K G b q L R i m h)) q L R m (swp (dual K) h)

/-- The map between the two disks. -/
def bb (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : ℂ → ℂ :=
  Bb (lE K b q L R i h) (lp K G b q L R i m h) (q i) (q m) (AA K G b q L R i m h)

/-- The argument of its derivative. -/
def al (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) (w : ℂ) : ℝ :=
  At (lE K b q L R i h) (AA K G b q L R i m h) w - arl (lp K G b q L R i m h) (bb K G b q L R i m h w)

namespace Env
variable (E : Env K G F q L R)
include E

/-- The first point is in the domain. -/
theorem ix_mem (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m, q (ix K G b q L R i m h) ∈ points (Dw K G b q L R i m h) := by
  filter_upwards [E.pe_sc b i m, E.pe_mem b i m] with h S hE
  have h1 := dw_points S hE
  have ho : IsOpen (Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h)) := S.dm_open
  obtain ⟨a, ha⟩ := (E.base b).sites.dense.1.exists_mem_open ho ⟨_, _, I_H, rfl⟩
  exact Nat.sInf_mem (s := {a | q a ∈ points (Dw K G b q L R i m h)}) ⟨a, by rw [mem_ofPred_eq, h1]; exact ha⟩

/-- **The scene with the second disk.** -/
theorem pe_tw (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m, swp (dual K) h ∈ act (dual K) (q (ix K G b q L R i m h)) q m ∧
    Tw (dual K) q (q b) (L · h) (R · h) (L · (swp (dual K) h)) (R · (swp (dual K) h)) (ctr (dual K) h) (ctr (dual K) (swp (dual K) h)) i m
      (lE K b q L R i h) (lp K G b q L R i m h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m)) := by
  filter_upwards [E.pe_ae.2 ((E.tw_all b i).mono fun _ h => h m), E.pe_sc b i m, E.pe_mem b i m, E.ix_mem b i m] with h h1 S hE h2
  rw [dw_points S hE] at h2
  exact h1 _ h2

/-- The code of the second disk is measurable. -/
theorem lp_code (b i m : ℕ) : AEMeasurable (fun h => (lp K G b q L R i m h).chartCode) (PE K b q L R i m) := by
  have hm : ∀ a, MeasurableSet {V : Window | q a ∈ points V} := fun a => by
    simpa only [singleton_subset_iff] using N4_7Inv.measurableSet_compact_sub (isCompact_singleton (x := q a))
  have hD : AEMeasurable (Dw K G b q L R i m) (PE K b q L R i m) := (E.dw_meas b i m).mono_ac Measure.restrict_le_self.absolutelyContinuous
  let T : ℕ → Set PlaneField := fun a => {h | q a ∈ points (Dw K G b q L R i m h)} ∩ ⋂ a', ⋂ _ : a' < a, {h | q a' ∈ points (Dw K G b q L R i m h)}ᶜ
  have hT : ∀ a, NullMeasurableSet (T a) (PE K b q L R i m) := fun a =>
    (hD.nullMeasurableSet_preimage (hm a)).inter (.iInter fun a' => .iInter fun _ => (hD.nullMeasurableSet_preimage (hm a')).compl)
  have hTa : ∀ a, ∀ h ∈ T a, ix K G b q L R i m h = a := fun a h ⟨h1, h2⟩ => by
    refine le_antisymm (Nat.sInf_le h1) (not_lt.1 fun h3 => ?_)
    have h4 := mem_iInter₂.1 h2 _ h3
    exact h4 (Nat.sInf_mem (s := {a | q a ∈ points (Dw K G b q L R i m h)}) ⟨a, h1⟩)
  have hc : ∀ᵐ h ∂PE K b q L R i m, h ∈ ⋃ a, T a := by
    filter_upwards [E.ix_mem b i m] with h h1
    refine mem_iUnion.2 ⟨ix K G b q L R i m h, h1, mem_iInter₂.2 fun a' ha' h2 => ?_⟩
    exact absurd (Nat.sInf_le (s := {a | q a ∈ points (Dw K G b q L R i m h)}) h2) (not_le.2 ha')
  rw [← Measure.restrict_eq_self_of_ae_mem hc]
  refine aemeasurable_iUnion_iff.2 fun a => ?_
  have hs := N36_2Fin.measurable_swp E.flow
  have hac : ((PE K b q L R i m).restrict (T a)).map (swp (dual K)) ≪ lawAt (dual K) (q a) q m := by
    refine Measure.AbsolutelyContinuous.mk fun s hsm h0 => ?_
    rw [Measure.map_apply hs hsm]
    have h1 : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ act (dual K) (q a) q m → h ∉ s := ae_imp_of_ae_restrict (measure_eq_zero_iff_ae_notMem.1 h0)
    rw [← N36_2Fin.law_swp E.flow] at h1
    have h2 := ae_of_ae_map hs.aemeasurable h1
    refine measure_eq_zero_iff_ae_notMem.2 ((ae_restrict_iff'₀ (hT a)).2 ?_)
    filter_upwards [E.pe_ae.2 (h2.mono fun _ h _ => h), E.pe_tw b i m] with h h3 h4 h5
    refine h3 ?_
    have h6 := h4.1
    rwa [hTa a h h5] at h6
  refine (((E.code_meas a m).mono_ac hac).comp_measurable hs).congr ((ae_restrict_iff'₀ (hT a)).2 (ae_of_all _ fun h h1 => ?_))
  show (len (dual K) (q a) q L R m (swp (dual K) h)).chartCode = (lp K G b q L R i m h).chartCode
  unfold lp; rw [hTa a h h1]

/-- **The map between the disks is measurable.** -/
theorem bb_meas (b i m : ℕ) {w : ℂ} (hw : w ∈ H) : AEMeasurable (fun h => bb K G b q L R i m h w) (PE K b q L R i m) :=
  inv_meas (E.lp_code b i m) ((E.pe_tw b i m).mono fun _ S => S.2.val') (q m) ((E.pe_tw b i m).mono fun _ S => S.2.conf') (E.ps_meas b i m hw)
    ((E.pe_tw b i m).mono fun _ S => S.2.ps_mem hw)

theorem al_meas (b i m : ℕ) {w : ℂ} (hw : w ∈ H) : AEMeasurable (fun h => al K G b q L R i m h w) (PE K b q L R i m) := by
  have h1 := rnd_val (F := fun h => arl (lp K G b q L R i m h)) (fun z hz => arl_meas (E.lp_code b i m) ((E.pe_tw b i m).mono fun _ S => S.2.val') hz)
    (E.bb_meas b i m hw) ((E.pe_tw b i m).mono fun _ S => S.2.bb_mem hw)
    ((E.pe_tw b i m).mono fun _ S => (prj_lift (z := 0) S.2.val').1)
  exact (E.at_meas b i m hw).sub h1

end Env
end IGBlueprint.Lib.N48_2Fin
