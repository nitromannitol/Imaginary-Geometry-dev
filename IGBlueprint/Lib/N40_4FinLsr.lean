import IGBlueprint.Lib.N40_4FinLsa

/-!
# Node 40.4: the law of the state of the entrance ray at a fixed time

`start_ent`: at the time `-n` one lift of the entrance ray and of its field gives a state (with principal turn at this time)
and a field in the disk, such that given the state the field has the law of the word of the state.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem measurable_radC)
open IGBlueprint.Lib.N29_1 (ExteriorRecord cutExteriorField)

variable {p : Seed} {K θ : ℝ} {F : CircleWord → DiskField → Radial} {S : List (ℝ × ℤ)} {j : ℕ}

theorem Lw.congr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → St × DiskField} (h : Lw p S j P X)
    (hY : Measurable Y) (hXY : X =ᵐ[P] Y) : Lw p S j P Y := by
  refine ⟨hY, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h.good, hXY] with ω h1 h2
    rw [← h2]; exact h1
  · have e1 : P {ω | (Y ω).1 ∈ A ∧ (Y ω).2 ∈ B} = P {ω | (X ω).1 ∈ A ∧ (X ω).2 ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hXY] with ω h1
      refine propext ?_
      show ((Y ω).1 ∈ A ∧ (Y ω).2 ∈ B) ↔ ((X ω).1 ∈ A ∧ (X ω).2 ∈ B)
      rw [h1]
    have e2 : ({ω | (Y ω).1 ∈ A} : Set Ω) =ᵐ[P] {ω | (X ω).1 ∈ A} := by
      filter_upwards [hXY] with ω h1
      refine propext ?_
      show (Y ω).1 ∈ A ↔ (X ω).1 ∈ A
      rw [h1]
    rw [e1, h.law A B hA hB, Measure.restrict_congr_set e2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hXY] with ω h1
    rw [h1]

theorem measurable_subP : Measurable fun x : Fld punctured × Fld punctured => x.1 - x.2 :=
  N25_2.measurable_fld_iff.2 fun φ => ((N25_2.measurable_eval φ).comp measurable_fst).sub
    ((N25_2.measurable_eval φ).comp measurable_snd)

theorem measurable_addD : Measurable fun x : DiskField × DiskField => x.1 + x.2 :=
  N25_2.measurable_fld_iff.2 fun φ => ((N25_2.measurable_eval φ).comp measurable_fst).add
    ((N25_2.measurable_eval φ).comp measurable_snd)

open Classical in
/-- The extension over the centre on the set `R`. -/
def fil (R : Set (Fld punctured)) (k : Fld punctured) : DiskField := if k ∈ R then fillPoint k else 0

theorem fil_spec {R : Set (Fld punctured)} (hR : ∀ k ∈ R, Filled k) {k : Fld punctured} (hk : k ∈ R) :
    Fills (fil R k) ∧ restrictField punctured (fil R k) = k := by
  obtain ⟨g, hg, rfl⟩ := hR k hk
  have : fil R (restrictField punctured g) = g := by
    unfold fil; rw [ite_eq_left hk, fill_eq hg]
  rw [this]; exact ⟨hg, rfl⟩

theorem measurable_fil {R : Set (Fld punctured)} (mR : MeasurableSet R) (hR : ∀ k ∈ R, Filled k) : Measurable (fil R) := by
  classical
  have h1 : Measurable fun k : R => fillPoint k.1 := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    refine measurable_of_tendsto_metrizable (f := fun n (k : R) => k.1 (asTest punctured fun z => φ z * fillCut ((2:ℂ)^n*z)))
      (fun n => (N25_2.measurable_eval _).comp measurable_subtype_coe) (tendsto_pi_nhds.2 fun k => ?_)
    obtain ⟨g, hg, hgk⟩ := hR k.1 k.2
    show Tendsto (fun n => k.1 _) atTop (𝓝 (fillPoint k.1 φ))
    rw [hgk, fill_eq hg]
    exact hg φ
  have : fil R = fun k => if h : k ∈ R then fillPoint k else 0 := by
    funext k; unfold fil; by_cases h : k ∈ R <;> simp [h]
  rw [this]
  exact Measurable.dite h1 measurable_const mR

theorem start_ent (hp : p.sector K) (hθ : θ ∈ strictAngles) (hF : Choice p F) (n : ℕ) :
    ∃ X : PlanePair p → St × DiskField, Lw p [(p.ρ, 1)] 0 (entrance p) X ∧
      ∀ᵐ x ∂entrance p, ∃ i l : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (l * p.r)) ∧
        X x = (rayS p.ρ (-n) (x.1.addIndex i), (x.1.addIndex i).inDisk p (-n) (shift x.2.rep (l * p.r))) := by
  classical
  have hr := N21_2.seed_r_pos hp.2.2.1
  have hq : 0 < p.q := hp.2.2.1.1
  have := N24_5.Closed.isProb_entrance hp.2.2.1
  obtain ⟨N', hN', hNf⟩ := exists_fillset p
  obtain ⟨E, hE, hEa, hEg⟩ := N28_3.exists_uniform_absolute_bank_event
  obtain ⟨E', R, mR, hE', hER, hRf⟩ := exists_filled_set
  set s : ℝ := -(n : ℝ) with hs
  obtain ⟨L, hG, hLm, hLp, hL⟩ := exists_restart hp.2.2.1 s
  have hNN := hN' [(p.ρ, 1)] 0
  have hnice := ae_rayNice hp
  have : Nonempty (ModField punctured p.r) := ⟨reduceField p.r 0⟩
  let mn : ExteriorRecord → DiskField := fun z => regular dWin (z.2.2.harmonic p.q p.C)
  have hmn : Measurable mn := (measurable_harm p).comp measurable_snd.snd
  let ix : ℕ → ℤ := Equiv.intEquivNat.symm
  let lf : ℕ → ExteriorRecord × (Radial × ModField punctured p.r) → Fld punctured := fun k x =>
    shift x.2.2.rep (ix k * p.r) - restrictField punctured (mn x.1)
  have hlf (k : ℕ) : Measurable (lf k) := by
    have h2 : Measurable fun x : ExteriorRecord × (Radial × ModField punctured p.r) => shift x.2.2.rep (ix k * p.r) :=
      ((N25_2.measurable_add_fld (regular punctured fun _ => (ix k:ℝ) * p.r)).comp
        (N29_1.measurable_rep_window punctured_nonempty hr)).comp measurable_snd.snd
    exact measurable_subP.comp (h2.prodMk ((N25_2.measurable_restrictField punctured_le).comp (hmn.comp measurable_fst)))
  let c : ℕ → ExteriorRecord × (Radial × ModField punctured p.r) → DiskField := fun k x => fil R (lf k x) + mn x.1
  have hc (k : ℕ) : Measurable (c k) := measurable_addD.comp (((measurable_fil mR hRf).comp (hlf k)).prodMk
    (hmn.comp measurable_fst))
  let G := GoodS p F s (n : ℝ≥0) N' E
  have mG : MeasurableSet G := measurableSet_goodS hF hNN.1 hE s (n : ℝ≥0)
  let Sk : ℕ → Set (ExteriorRecord × (Radial × ModField punctured p.r)) := fun k =>
    {x | lf k x ∈ R ∧ (x.1, (x.2.1, c k x)) ∈ G}
  have mS (k : ℕ) : MeasurableSet (Sk k) := (hlf k mR).inter
    ((measurable_fst.prodMk (measurable_snd.fst.prodMk (hc k))) mG)
  have hrestr : ∀ k x, lf k x ∈ R → restrictField punctured (c k x) = shift x.2.2.rep (ix k * p.r) := fun k x hx => by
    show restrictField punctured (fil R (lf k x) + mn x.1) = _
    rw [restrict_add', (fil_spec hRf hx).2]
    exact sub_add_cancel _ _
  have hgood : ∀ᵐ x ∂entrance p, ∀ᵐ y ∂L (x.1.record p.ρ s), (x.1.record p.ρ s, y) ∈ G ∧
      y.2 - mn (x.1.record p.ρ s) ∈ E' := by
    filter_upwards [hL, ae_generated hp.2.2.1, hnice] with x h2 he hi
    obtain ⟨h3, h4⟩ := record_word hp.2.2.1 he s
    rw [h2]
    refine (ae_goodS hp hθ hF hNN hE hEa s n h3 h4.1 fun m => ?_).and ?_
    · obtain ⟨k, hk⟩ := N22_1Fin.exists_turn (x.1.U s)
      have h5 : (x.1.addIndex (m - k)).U s = -x.1.w s + m * fullTurn := by
        show x.1.U s + ((m - k : ℤ) : ℝ) * fullTurn = _
        unfold PlaneRay.w; push_cast; linarith
      rw [stR_eq (N20_0.continuous_of_generated he).1 p.ρ s h5]
      exact ⟨_, held_rayS hp.2.2.1 (gen_addIndex he _) (hi _) s⟩
    · have h5 : ∀ᵐ b ∂fieldLaw p (x.1.record p.ρ s).2.2, b - mn (x.1.record p.ρ s) ∈ E' := by
        have : ∃ E₀ : Set DiskField, MeasurableSet E₀ ∧ E₀ ⊆ E' ∧ ∀ᵐ g ∂gffLaw dWin fun _ => (0:ℝ), g ∈ E₀ := by
          obtain ⟨T, h6, h7, h8⟩ := exists_measurable_superset_of_null (ae_iff.1 hE')
          exact ⟨Tᶜ, h7.compl, fun g hg => by by_contra h9; exact hg (h6 h9), by rw [ae_iff]; simpa using h8⟩
        obtain ⟨E₀, m0, h6, h7⟩ := this
        unfold fieldLaw
        rw [N21_1Pair.diskGffLaw_eq_map_add
          ((contOn_harmonic (x.1.record p.ρ s).2.2 p.q p.C).locallyIntegrableOn dWin.isOpen.measurableSet)]
        have h8 : ∀ᵐ b ∂(gffLaw dWin fun _ => (0:ℝ)).map fun g => g + regular dWin ((x.1.record p.ρ s).2.2.harmonic p.q p.C),
            b - mn (x.1.record p.ρ s) ∈ E₀ := by
          refine (ae_map_iff (N25_2.measurable_add_fld _).aemeasurable
            ((measurable_subD.comp (measurable_id.prodMk measurable_const)) m0)).2 ?_
          filter_upwards [h7] with g hg
          show g + mn _ - mn _ ∈ E₀
          rwa [add_sub_cancel_right]
        exact h8.mono fun b hb => h6 hb
      rw [← (dlaw_coupling hq h4.1).2] at h5
      exact ae_of_ae_map measurable_snd.aemeasurable h5
  -- the integer of a good lift of the sample
  have hdet : ∀ x : PlanePair p, x.1.generated → ∀ (b : DiskField) (m₀ : ℤ),
      cutExteriorField p x.1 s x.2.rep = shift (restrictField punctured b) (m₀ * p.r) →
      (x.1.record p.ρ s, (x.1.inward s, b)) ∈ G → ∀ k : ℤ, x.1.U s = -x.1.w s + k * fullTurn →
      (x.1.addIndex (-k)).aligned p (shift x.2.rep ((-m₀ : ℤ) * p.r)) := by
    intro x he b m₀ hb hg k hk
    obtain ⟨-, hg2, hg3⟩ := hg
    have hd : x.1.inward s ∈ N21_3.Cset := continuous_turnA_iff.1 (hg2 0).2.1
    refine aligned_of_noise hp.2.2.1 he (by rw [hs]; simp) hk ?_ hd hg3 hEg
    rw [cut_shift he, hb, N25_2Pin.shift_shift]
    have : (m₀ : ℝ) * p.r + ((-m₀ : ℤ) : ℝ) * p.r = 0 := by push_cast; ring
    rw [this, N25_2Pin.shift_zero]
  have hturn : ∀ e : PlaneRay, ∃ k : ℤ, e.U s = -e.w s + k * fullTurn := fun e => by
    obtain ⟨m, hm⟩ := N22_1Fin.exists_turn (e.U s)
    exact ⟨m, by unfold PlaneRay.w; linarith⟩
  have hcut : ∀ x : PlanePair p, ∃ i : ℤ, cutExteriorField p x.1 s x.2.rep = shift (x.1.rechart p s x.2).rep (i * p.r) :=
    fun x => rep_reduce_shift hr _
  have hm₀ : ∀ (x : PlanePair p) (k : ℕ) (i : ℤ),
      cutExteriorField p x.1 s x.2.rep = shift (x.1.rechart p s x.2).rep (i * p.r) →
      (x.1.record p.ρ s, (x.1.inward s, x.1.rechart p s x.2)) ∈ Sk k →
      cutExteriorField p x.1 s x.2.rep = shift (restrictField punctured
        (c k (x.1.record p.ρ s, (x.1.inward s, x.1.rechart p s x.2)))) ((i - ix k : ℤ) * p.r) := by
    intro x k i hi hk
    rw [hrestr k _ hk.1, N25_2Pin.shift_shift, hi]
    congr 1; push_cast; ring
  obtain ⟨J, hJ, hJ1, hJ2⟩ := exists_lift_law (measurable_redD p) hG hLm hLp hc mS
    (by
      filter_upwards [hgood] with x hx
      filter_upwards [hx] with y ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := rep_reduce_shift hr (restrictField punctured y.2)
      refine ⟨Equiv.intEquivNat i, ?_⟩
      have h3 : lf (Equiv.intEquivNat i) (x.1.record p.ρ s, (y.1, redD p y.2)) =
          restrictField punctured (y.2 - mn (x.1.record p.ρ s)) := by
        show shift (redD p y.2).rep (ix (Equiv.intEquivNat i) * p.r) - _ = _
        rw [show ix (Equiv.intEquivNat i) = i from Equiv.symm_apply_apply _ _]
        rw [show shift (redD p y.2).rep (i * p.r) = restrictField punctured y.2 from hi.symm]
        have := restrict_add' (y.2 - mn (x.1.record p.ρ s)) (mn (x.1.record p.ρ s))
        rw [sub_add_cancel] at this
        rw [this]; exact add_sub_cancel_right _ _
      have h4 : c (Equiv.intEquivNat i) (x.1.record p.ρ s, (y.1, redD p y.2)) = y.2 := by
        have h5 := hER _ h2
        have h6 := h5
        obtain ⟨g, hg, hge⟩ := hRf _ h5
        have h7 : Fills y.2 := hNf _ _ (by simpa [N25_2Pin.shift_zero] using h1.1 0)
        have h8 : Fills (y.2 - mn (x.1.record p.ρ s)) := h7.sub (fills_regular (contOn_harmonic _ _ _))
        show fil R (lf _ _) + mn _ = _
        rw [h3]
        unfold fil
        rw [ite_eq_left h5, fill_eq h8, sub_add_cancel]
      refine ⟨⟨by rw [h3]; exact hER _ h2, ?_⟩, h4⟩
      show (x.1.record p.ρ s, (y.1, c _ _)) ∈ G
      rw [h4]; exact h1)
    (by
      filter_upwards [ae_generated hp.2.2.1] with x he k l hk hl
      obtain ⟨i, hi⟩ := hcut x
      obtain ⟨t, ht⟩ := hturn x.1
      have a1 := hdet x he _ _ (hm₀ x k i hi hk) hk.2 t ht
      have a2 := hdet x he _ _ (hm₀ x l i hi hl) hl.2 t ht
      have hf := (N24_5Ray.atTip_of_generated he 0).1
      have a3 := N29_1.aligned_index_add (k := ix l - ix k) hf hr a1 (j := -t) (by
        rw [N25_2Pin.shift_shift]
        have : ((-(i - ix k) : ℤ) : ℝ) * p.r + ((ix l - ix k : ℤ) : ℝ) * p.r = ((-(i - ix l) : ℤ) : ℝ) * p.r := by
          push_cast; ring
        rw [this]; exact a2)
      exact Equiv.intEquivNat.symm.injective (show ix k = ix l by omega))
  let smp : PlanePair p → ExteriorRecord × (Radial × ModField punctured p.r) := fun x =>
    (x.1.record p.ρ s, (x.1.inward s, x.1.rechart p s x.2))
  let X₀ : PlanePair p → St × DiskField := fun x => (stR p.ρ s 0 (x.1.record p.ρ s), J (smp x))
  have mX : AEMeasurable X₀ (entrance p) := ((measurable_stR _ _ _).comp_aemeasurable hG.1).prodMk
    (hJ.comp_aemeasurable (hG.1.prodMk hG.2.1))
  have hst : ∀ x : PlanePair p, x.1.generated → ∀ k : ℤ, x.1.U s = -x.1.w s + k * fullTurn →
      stR p.ρ s 0 (x.1.record p.ρ s) = rayS p.ρ s (x.1.addIndex (-k)) := fun x he k hk =>
    stR_eq (N20_0.continuous_of_generated he).1 p.ρ s (by
      show x.1.U s + ((-k : ℤ) : ℝ) * fullTurn = _
      rw [hk]; push_cast; ring)
  refine ⟨mX.mk X₀, ⟨mX.measurable_mk, ?_, fun A B hA hB => ?_⟩, ?_⟩
  · filter_upwards [mX.ae_eq_mk, ae_generated hp.2.2.1, hnice] with x h1 he hi
    obtain ⟨t, ht⟩ := hturn x.1
    rw [← h1]
    show GoodSt _ _ (stR p.ρ s 0 (x.1.record p.ρ s))
    rw [hst x he t ht]
    exact ⟨_, held_rayS hp.2.2.1 (gen_addIndex he _) (hi _) s⟩
  · have h1 := hJ2 (stR p.ρ s 0 ⁻¹' A) B (measurable_stR _ _ _ hA) hB
    have e1 : entrance p {x | (mX.mk X₀ x).1 ∈ A ∧ (mX.mk X₀ x).2 ∈ B} =
        entrance p {x | x.1.record p.ρ s ∈ stR p.ρ s 0 ⁻¹' A ∧ J (smp x) ∈ B} := by
      refine measure_congr ?_
      filter_upwards [mX.ae_eq_mk] with x hx
      refine propext ?_
      show ((mX.mk X₀ x).1 ∈ A ∧ (mX.mk X₀ x).2 ∈ B) ↔ _
      rw [← hx]; rfl
    have e2 : ({x | (mX.mk X₀ x).1 ∈ A} : Set (PlanePair p)) =ᵐ[entrance p] {x | x.1.record p.ρ s ∈ stR p.ρ s 0 ⁻¹' A} := by
      filter_upwards [mX.ae_eq_mk] with x hx
      refine propext ?_
      show (mX.mk X₀ x).1 ∈ A ↔ _
      rw [← hx]; rfl
    rw [e1, h1, Measure.restrict_congr_set e2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [mX.ae_eq_mk, hL, ae_generated hp.2.2.1] with x hx h2 he
    obtain ⟨h3, h4⟩ := record_word hp.2.2.1 he s
    rw [h2, (dlaw_coupling hq h4.1).2, ← hx]
    obtain ⟨t, ht⟩ := hturn x.1
    have h5 : (X₀ x).1.2.2.2.2 = (x.1.record p.ρ s).2.2 := by
      show CircleWord.reciprocal (_ - ((0:ℤ):ℝ) * fullTurn) (_ - ((0:ℤ):ℝ) * fullTurn) p.ρ = _
      rw [Int.cast_zero, zero_mul, sub_zero, sub_zero]; exact h3.symm
    rw [h5]
  · filter_upwards [mX.ae_eq_mk, hJ1, ae_generated hp.2.2.1] with x h1 ⟨k, hk, hJk⟩ he
    obtain ⟨i, hi⟩ := hcut x
    obtain ⟨t, ht⟩ := hturn x.1
    have a1 := hm₀ x k i hi hk
    refine ⟨-t, -(i - ix k), hdet x he _ _ a1 hk.2 t ht, ?_⟩
    rw [← h1]
    refine Prod.ext (hst x he t ht) ?_
    show J (smp x) = _
    rw [hJk]
    refine (inDisk_eq (hNf _ _ (by simpa [N25_2Pin.shift_zero] using hk.2.1 0)) ?_).symm
    show cutExteriorField p x.1 s _ = _
    rw [cut_shift he, a1, N25_2Pin.shift_shift]
    have : ((i - ix k : ℤ) : ℝ) * p.r + ((-(i - ix k) : ℤ) : ℝ) * p.r = 0 := by push_cast; ring
    rw [this, N25_2Pin.shift_zero]

end IGBlueprint.Lib.N40_4Fin
