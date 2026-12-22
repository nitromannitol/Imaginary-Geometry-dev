import IGBlueprint.Lib.N27_3K7Ray
import IGBlueprint.Lib.N27_3FinEx

/-!
# Node 27.3, piece K7: the codes after two cut times agree

`codes_fix`: for one choice of the rational data, almost surely the codes of the two rays after their cut times
agree in every rational region close to an arc of the first ray. `ae_codes`: the statement `Codes` holds almost
surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N22_1Fin (Good Adm)
open IGBlueprint.Lib.N27_3K1 (rcd_geo)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {U : Window} {m : ℂ → ℝ} {z : Fin 2 → ℂ}
  {θ : Fin 2 → ℝ} {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray}

/-- The reading of a field at a ray, moved back to the plane. -/
def rdg (k : ℝ) (U : Window) (z : ℂ) (θ : ℝ) (D : Set ℂ) (Φ : (ℝ × PlaneRay) × (Ix → ℝ) → Cd) (ρ : Rcd)
    (f : Fld U) : Cd :=
  sft z (Φ (ρ, readF (around U z) D (hol ρ.2) (moveField (around U z) z (θ * chi k) f)))

theorem measurable_rdg {z : ℂ} {θ : ℝ} {D : Set ℂ} {Φ : (ℝ × PlaneRay) × (Ix → ℝ) → Cd} (hΦ : Measurable Φ) :
    Measurable fun y : Rcd × Fld U => rdg k U z θ D Φ y.1 y.2 := by
  refine (measurable_sft z).comp (hΦ.comp (measurable_fst.prodMk ?_))
  exact measurable_readF ((N28_2Fin.measurable_moveField N28_2Fin.around_maps).comp measurable_snd) fun C hC =>
    measurable_fst.snd (meas_hol hC)

theorem codes_fix (hk : flowing k) (hJ : N27_3K1.JointLawM k) (hU : properData U m)
    (hF : OrdinaryFamily (.proper U m) k P z θ h γ) (n : ℕ) (b d : ℚ × ℚ × ℚ) (q : Fin 2 → ℚ) (hsub : rb b ⊆ rb d)
    (hwin : ∀ i w, w + z i ∈ closure (rb d) → w ∈ points (lev U (z i) n)) :
    ∀ᵐ x ∂P, ∀ T : Fin 2 → ℝ, Cuts U z n b d q (fun i => γ x i n) T →
      ∀ r > T 0, (∀ t ∈ Ioc (T 0) r, crv (z 0) (γ x 0 n) t ∈ rb d \ (fun w => w + z 0) '' (γ x 0 n).trace (T 0)) →
        ∃ ε > 0, ∀ Q : Rat3, crv (z 0) (γ x 0 n) '' Icc (T 0) r ⊆ points (Bq Q) →
          points (Bq Q) ⊆ thickening ε (crv (z 0) (γ x 0 n) '' Icc (T 0) r) →
            cod (crv (z 0) (γ x 0 n)) (T 0) (points (Bq Q)) = cod (crv (z 1) (γ x 1 n)) (T 1) (points (Bq Q)) := by
  have hP : IsProbabilityMeasure P := hF.2.2.1
  have hrays := hF.2.2.2.2.1
  have R := fun i => ray_cut hk hU (hrays i) n (b := b) (fun w hw => hwin i w (subset_closure (hsub hw))) (q i)
  -- levels are inside the window
  have hlev : ∀ i, lev U (z i) n ≤ around U (z i) := fun i => by
    have hE := N27_3K1.laws_around hk ⟨hU.1, hU.2.1, hU.2.2.2.1, hU.2.2.2.2⟩ (hrays i).1 (θ i * chi k)
    exact subset_closure.trans (hE.ex.1 n).1.2.2.2
  have hdU : rb d ⊆ points U := fun w hw => by
    have h1 := hwin 0 (w - z 0) (by rw [sub_add_cancel]; exact subset_closure hw)
    have h2 := N25_1Fin.mem_around.1 (hlev 0 h1)
    rwa [sub_add_cancel] at h2
  obtain ⟨M, K, hM, hK, hJx⟩ := hJ U m P z θ h γ hU hF n (fun i => cT U (z i) n b (q i)) fun i => (R i).1
  -- the readers
  have hrd : ∀ (Q F : Rat3) (i : Fin 2), ∃ Φ : (ℝ × PlaneRay) × (Ix → ℝ) → Cd, Measurable Φ ∧ (rgn (z 0) F ⊆ rb d →
      ∀ᵐ x ∂P, Ready (lev U (z i) n) (Seed.flow k 0 0).ρ ((· + z i) ⁻¹' points (Bq Q)) ((· + z i) ⁻¹' rgn (z 0) F)
          (γ x i n) (cT U (z i) n b (q i) (γ x i n)) →
        cod (γ x i n).η (cT U (z i) n b (q i) (γ x i n)) ((· + z i) ⁻¹' points (Bq Q)) =
          Φ (rcdAt (cT U (z i) n b (q i)) (γ x i n), readF (around U (z i)) ((· + z i) ⁻¹' rgn (z 0) F)
            ((γ x i n).trace (cT U (z i) n b (q i) (γ x i n))) (moveField (around U (z i)) (z i) (θ i * chi k) (h x))) ∧
        Reads k (lev U (z i) n) (around U (z i)) (γ x i n) (cT U (z i) n b (q i) (γ x i n))
          ((· + z i) ⁻¹' points (Bq Q)) ((· + z i) ⁻¹' rgn (z 0) F)
          (fun s => Φ (rcdAt (cT U (z i) n b (q i)) (γ x i n), s))) := fun Q F i => by
    by_cases hF' : rgn (z 0) F ⊆ rb d
    · obtain ⟨Φ, h1, h2⟩ := (R i).2.2 _ _ ((Bq Q).isOpen.preimage (by fun_prop : Continuous (· + z i)))
        ((isOpen_rgn (z 0) F).preimage (by fun_prop : Continuous (· + z i)))
        fun w hw => N25_1Fin.mem_around.2 (hdU (hF' hw))
      exact ⟨Φ, h1, fun _ => h2⟩
    · exact ⟨fun _ _ => True, measurable_const, fun h1 => absurd h1 hF'⟩
  choose Φ hΦ hrd using hrd
  -- the exceptional sets
  let Bad : Rat3 → Rat3 → Set (((Fin 2 → Rcd) × Fld U) × Fld U) := fun Q F =>
    {y | rdg k U (z 0) (θ 0) ((· + z 0) ⁻¹' rgn (z 0) F) (Φ Q F 0) (y.1.1 0) y.2 ≠
      rdg k U (z 1) (θ 1) ((· + z 1) ⁻¹' rgn (z 0) F) (Φ Q F 1) (y.1.1 1) y.2}
  have hBad : ∀ Q F, MeasurableSet (Bad Q F) := fun Q F => by
    have h1 : ∀ i : Fin 2, Measurable fun y : ((Fin 2 → Rcd) × Fld U) × Fld U =>
        rdg k U (z i) (θ i) ((· + z i) ⁻¹' rgn (z 0) F) (Φ Q F i) (y.1.1 i) y.2 := fun i => by
      have h2 : Measurable fun y : ((Fin 2 → Rcd) × Fld U) × Fld U => (y.1.1 i, y.2) :=
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
      exact (measurable_rdg (k := k) (U := U) (z := z i) (θ := θ i) (D := (· + z i) ⁻¹' rgn (z 0) F) (hΦ Q F i)).comp h2
    exact meas_ne (h1 0) (h1 1)
  have hnull : ∀ᵐ x ∂P, ∀ Q F, K ((fun i => rcdAt (cT U (z i) n b (q i)) (γ x i n)), M x)
      {f | (((fun i => rcdAt (cT U (z i) n b (q i)) (γ x i n)), M x), f) ∈ Bad Q F} = 0 →
      (((fun i => rcdAt (cT U (z i) n b (q i)) (γ x i n)), M x), h x) ∉ Bad Q F :=
    ae_all_iff.2 fun Q => ae_all_iff.2 fun F => ae_of_fibres hK (hBad Q F) (ae_of_all _ fun _ h1 => h1)
  have hrd' : ∀ᵐ x ∂P, ∀ (Q F : Rat3) (i : Fin 2), rgn (z 0) F ⊆ rb d →
      Ready (lev U (z i) n) (Seed.flow k 0 0).ρ ((· + z i) ⁻¹' points (Bq Q)) ((· + z i) ⁻¹' rgn (z 0) F)
          (γ x i n) (cT U (z i) n b (q i) (γ x i n)) →
        cod (γ x i n).η (cT U (z i) n b (q i) (γ x i n)) ((· + z i) ⁻¹' points (Bq Q)) =
          Φ Q F i (rcdAt (cT U (z i) n b (q i)) (γ x i n), readF (around U (z i)) ((· + z i) ⁻¹' rgn (z 0) F)
            ((γ x i n).trace (cT U (z i) n b (q i) (γ x i n))) (moveField (around U (z i)) (z i) (θ i * chi k) (h x))) ∧
        Reads k (lev U (z i) n) (around U (z i)) (γ x i n) (cT U (z i) n b (q i) (γ x i n))
          ((· + z i) ⁻¹' points (Bq Q)) ((· + z i) ⁻¹' rgn (z 0) F)
          (fun s => Φ Q F i (rcdAt (cT U (z i) n b (q i)) (γ x i n), s)) := by
    refine ae_all_iff.2 fun Q => ae_all_iff.2 fun F => ae_all_iff.2 fun i => ?_
    by_cases hF' : rgn (z 0) F ⊆ rb d
    · filter_upwards [hrd Q F i hF'] with x h1 _ using h1
    · exact ae_of_all _ fun x h1 => absurd h1 hF'
  filter_upwards [hJx, hnull, hrd', ae_all_iff.2 fun i => (R i).2.1] with x ⟨g, hg1, hg2, hg3⟩ a2 a3 a4 T hc r hr harc
  have hT : ∀ i, T i = cT U (z i) n b (q i) (γ x i n) := hc.time
  obtain rfl : T = fun i => cT U (z i) n b (q i) (γ x i n) := funext hT
  have hgood : ∀ i, γ x i n ∈ Good := fun i => (a4 i).1.good
  have hgeo : ∀ i, (γ x i n).geometricTo ((γ x i n).exitTime (lev U (z i) n)) := fun i => (a4 i).1.2.1.1
  have hcr : Continuous (crv (z 0) (γ x 0 n)) := (hgood 0).2.1.add continuous_const
  obtain ⟨F, ε, hε, hFd, hsite⟩ := site hk hU.1 (V := fun i => lev U (z i) n) (e := fun i => γ x i n) (z := z)
    (θ := θ) (fun i => (a4 i).2.2 _ (a4 i).2.1 (hc.new i)) hgeo (fun i => (a4 i).2.1) hdU hc.tip hc.mem hc.start
    (by rw [hul_eq, hul_eq]; exact hc.same) hwin hr hcr.continuousOn (by rw [hul_eq]; exact harc) hg1 hg3
  refine ⟨ε, hε, fun Q hQ1 hQ2 => ?_⟩
  obtain ⟨hrdy, hae⟩ := hsite _ (Bq Q).isOpen hQ1 hQ2
  have hKcl : ∀ i, IsClosed ((γ x i n).trace (cT U (z i) n b (q i) (γ x i n))) := fun i =>
    (N24_3Fin.hull_trace (hgeo i) (a4 i).2.1).comp.isClosed
  let W : Fin 2 → Window := fun i => ⟨(· + z i) ⁻¹' rgn (z 0) F \ (γ x i n).trace (cT U (z i) n b (q i) (γ x i n)),
    ((isOpen_rgn (z 0) F).preimage (by fun_prop : Continuous (· + z i))).sdiff (hKcl i)⟩
  have hWA : ∀ i, W i ≤ around U (z i) := fun i w hw => N25_1Fin.mem_around.2 (hdU (hFd hw.1))
  have hgr : ∀ i, (rcd (γ x i n) (cT U (z i) n b (q i) (γ x i n))).2.geometricTo
      (rcd (γ x i n) (cT U (z i) n b (q i) (γ x i n))).1 := fun i => rcd_geo (hgeo i) (a4 i).2.1
  have hB := points_rest (U := U) (z := z) (r := fun i => rcd (γ x i n) (cT U (z i) n b (q i) (γ x i n))) hgr
  set B := rest U z fun i => rcd (γ x i n) (cT U (z i) n b (q i) (γ x i n)) with hBd
  have hBU : B ≤ U := fun w hw => by
    have h1 : w ∈ points B := hw
    rw [hB] at h1; exact h1.1
  have hsame : hul (z 0) (rcd (γ x 0 n) (cT U (z 0) n b (q 0) (γ x 0 n))) ∩ rb d =
      hul (z 1) (rcd (γ x 1 n) (cT U (z 1) n b (q 1) (γ x 1 n))) ∩ rb d := by
    rw [hul_eq, hul_eq]; exact hc.same
  have hWB : ∀ i, MapsTo (fun w => w + z i) (points (W i)) (points B) := by
    have h1 : ∀ i, ∀ w ∈ points (W i), w + z i ∉ hul (z i) (rcd (γ x i n) (cT U (z i) n b (q i) (γ x i n))) :=
      fun i w hw h2 => hw.2 (by simpa using mem_hul'.1 h2)
    intro i w hw
    show w + z i ∈ _
    rw [hB]
    refine ⟨hdU (hFd hw.1), ?_⟩
    have h2 := h1 i w hw
    have h3 : w + z i ∈ rb d := hFd hw.1
    fin_cases i
    · exact fun h4 => h4.elim h2 fun h5 => h2 (hsame.symm.subset ⟨h5, h3⟩).1
    · exact fun h4 => h4.elim (fun h5 => h2 (hsame.subset ⟨h5, h3⟩).1) h2
  -- the readings are readings of the field in the open rest
  have hread : ∀ i (f : Fld U), rdg k U (z i) (θ i) ((· + z i) ⁻¹' rgn (z 0) F) (Φ Q F i)
      (rcdAt (cT U (z i) n b (q i)) (γ x i n)) f = sft (z i) (Φ Q F i (rcdAt (cT U (z i) n b (q i)) (γ x i n),
        rd (around U (z i)) (W i) (pullAdd (W i) (fun v => v + z i) (fun _ => θ i * chi k) (restrictField B f)))) := by
    intro i f
    unfold rdg
    have e1 : hol (rcdAt (cT U (z i) n b (q i)) (γ x i n)).2 = (γ x i n).trace (cT U (z i) n b (q i) (γ x i n)) :=
      hol_absolute (hgood i) _
    rw [e1, readF_eq (hWA i) rfl, N25_6Fin.pullAdd_restr (by fun_prop) (add_left_injective _).injOn (hWB i) hBU
      continuousOn_const]
    congr 4
    unfold moveField
    rw [← pullAdd_self (hWA i), N4_6FieldCompose.pullAdd_comp (g := fun z => z) (by fun_prop)
      (add_left_injective _).injOn (fun w hw => N25_1Fin.mem_around.1 hw) continuousOn_const
      differentiableOn_id (injOn_id _) (fun u hu => hWA i hu) continuousOn_const]
    exact N4_6FieldRead.pullAdd_congr_on _ (fun u _ => rfl) fun u _ => add_zero _
  have hres := hae (fun i => around U (z i)) W (fun i s => Φ Q F i (rcdAt (cT U (z i) n b (q i)) (γ x i n), s))
    (fun i => (hΦ Q F i).comp (measurable_const.prodMk measurable_id)) (fun i => (a3 Q F i hFd (hrdy i)).2)
    fun i => rfl
  have h0 : K ((fun i => rcdAt (cT U (z i) n b (q i)) (γ x i n)), M x)
      {f | (((fun i => rcdAt (cT U (z i) n b (q i)) (γ x i n)), M x), f) ∈ Bad Q F} = 0 := by
    have hg2' : (K ((fun i => rcdAt (cT U (z i) n b (q i)) (γ x i n)), M x)).map (restrictField B) = gffLaw B g := hg2
    rw [← hg2'] at hres
    have h1 := ae_of_ae_map (N37_3.measurable_restrictField hBU).aemeasurable hres
    refine measure_mono_null (fun f hf => ?_) (ae_iff.1 h1)
    refine fun h2 => hf ?_
    show rdg k U (z 0) (θ 0) _ (Φ Q F 0) _ f = rdg k U (z 1) (θ 1) _ (Φ Q F 1) _ f
    rw [hread 0 f, hread 1 f]; exact h2
  have h1 : rdg k U (z 0) (θ 0) _ (Φ Q F 0) _ (h x) = rdg k U (z 1) (θ 1) _ (Φ Q F 1) _ (h x) :=
    not_not.1 (a2 Q F h0)
  have h2 : ∀ i : Fin 2, cod (crv (z i) (γ x i n)) (cT U (z i) n b (q i) (γ x i n)) (points (Bq Q)) =
      rdg k U (z i) (θ i) ((· + z i) ⁻¹' rgn (z 0) F) (Φ Q F i) (rcdAt (cT U (z i) n b (q i)) (γ x i n)) (h x) := by
    intro i
    have e1 : hol (rcdAt (cT U (z i) n b (q i)) (γ x i n)).2 = (γ x i n).trace (cT U (z i) n b (q i) (γ x i n)) :=
      hol_absolute (hgood i) _
    unfold rdg
    rw [e1, ← (a3 Q F i hFd (hrdy i)).1]
    exact cod_move _ _ _ _
  exact (h2 0).trans (h1.trans (h2 1).symm)

/-- **The codes after two cut times agree.** -/
theorem ae_codes (hk : flowing k) (hJ : N27_3K1.JointLawM k) (hU : properData U m)
    (hF : OrdinaryFamily (.proper U m) k P z θ h γ) : ∀ᵐ x ∂P, Codes U z (γ x) := by
  have h1 : ∀ᵐ x ∂P, ∀ (n : ℕ) (b d : ℚ × ℚ × ℚ) (q : Fin 2 → ℚ), rb b ⊆ rb d →
      (∀ i w, w + z i ∈ closure (rb d) → w ∈ points (lev U (z i) n)) → ∀ T : Fin 2 → ℝ,
      Cuts U z n b d q (fun i => γ x i n) T → ∀ r > T 0,
        (∀ t ∈ Ioc (T 0) r, crv (z 0) (γ x 0 n) t ∈ rb d \ (fun w => w + z 0) '' (γ x 0 n).trace (T 0)) →
        ∃ ε > 0, ∀ Q : Rat3, crv (z 0) (γ x 0 n) '' Icc (T 0) r ⊆ points (Bq Q) →
          points (Bq Q) ⊆ thickening ε (crv (z 0) (γ x 0 n) '' Icc (T 0) r) →
            cod (crv (z 0) (γ x 0 n)) (T 0) (points (Bq Q)) = cod (crv (z 1) (γ x 1 n)) (T 1) (points (Bq Q)) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun b => ae_all_iff.2 fun d => ae_all_iff.2 fun q => ?_
    by_cases h1 : rb b ⊆ rb d ∧ ∀ i w, w + z i ∈ closure (rb d) → w ∈ points (lev U (z i) n)
    · filter_upwards [codes_fix hk hJ hU hF n b d q h1.1 h1.2] with x h2 _ _ using h2
    · exact ae_of_all _ fun x h2 h3 => absurd ⟨h2, h3⟩ h1
  filter_upwards [h1] with x h2 n b d q T hc using h2 n b d q hc.sub hc.win T hc

end IGBlueprint.Lib.N27_3K7
