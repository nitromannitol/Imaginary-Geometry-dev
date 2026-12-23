import IGBlueprint.Lib.N65_4FinDefs
import IGBlueprint.Lib.N47_3FinRda
import IGBlueprint.Lib.N27_5Fam
import IGBlueprint.Lib.N31_2Fin
import IGBlueprint.Lib.N64_3FinLcs

/-!
# Node 65.4, `RayStep`: the rays of a dense list

`ordinary_half`: the rays of the half-plane are a family over the field. `fol_go`: a common arc of two rays goes on as long as the first ray lives.
`rayStep`: `RayStep` is proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg Fol LocArc)

/-! ### The family -/

/-- **Functions of the field are independent over the field.** -/
theorem indep_fun {Ω X Y ι : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} (hF : AEMeasurable F P) {G : X → ι → Y} (hG : Measurable G) : IndependentOver P F fun ω => G (F ω) := by
  refine ⟨fun x => Measure.dirac (G x), ⟨hF, hG.comp_aemeasurable hF, (Measure.measurable_dirac.comp hG).aemeasurable,
    ae_of_all _ fun x => inferInstance, fun A B hA hB => ?_⟩, ae_of_all _ fun x => ?_⟩
  · have h1 : ∀ ω, Measure.dirac (G (F ω)) B = (F ⁻¹' (G ⁻¹' B)).indicator 1 ω := fun ω => by
      rw [Measure.dirac_apply' _ hB]; rfl
    simp only [h1]
    have h2 : NullMeasurableSet (F ⁻¹' (G ⁻¹' B)) P := hF.nullMeasurable (hG hB)
    rw [lintegral_indicator_one₀ (h2.mono_ac Measure.restrict_le_self.absolutelyContinuous),
      Measure.restrict_apply₀ (h2.mono_ac Measure.restrict_le_self.absolutelyContinuous), inter_comm]
    rfl
  · show iIndepFun (fun i (z : ι → Y) => z i) (Measure.dirac (G x))
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S B hB
    have h1 : ∀ i ∈ S, Measure.dirac (G x) ((fun z : ι → Y => z i) ⁻¹' B i) = (if G x i ∈ B i then 1 else 0) := fun i hi => by
      rw [Measure.dirac_apply' _ ((hB i hi).preimage (measurable_pi_apply i))]; simp [indicator]
    have h2 : MeasurableSet (⋂ i ∈ S, (fun z : ι → Y => z i) ⁻¹' B i) := S.measurableSet_biInter fun i hi => (hB i hi).preimage (measurable_pi_apply i)
    rw [Finset.prod_congr rfl h1, Measure.dirac_apply' _ h2, Finset.prod_ite_zero]
    simp [indicator]

/-- **The rays of the half-plane are a family over the field.** -/
theorem ordinary_half {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {z : ℕ → ℂ} (hz : ∀ i, z i ∈ H) (θ : ℝ) :
    OrdinaryFamily (.proper hWin b.mean) k b.law z (fun _ => θ) id fun h i => halfRay k θ b (z i) h := by
  have := N43_2Fin.isProb_law hk hb
  have hv := fun i => N43_2Fin.version (θ := θ) hk hb (hz i)
  exact ⟨hk, N43_1Fin.half_fits hb, this, ⟨aemeasurable_id, by
    rw [show (Background.proper hWin b.mean).law = b.law from ite_eq_right N43_1Fin.half_greenian.2.1]; exact Measure.map_id⟩, fun i => (hv i).2,
    indep_fun (F := id) aemeasurable_id (measurable_pi_iff.2 fun i => (hv i).1)⟩

/-! ### Common arcs go on -/

section Go

variable {x y : ℝ → ℂ} {A B : Set ℝ} {s u U : ℝ} {σ τ : ℝ → ℝ}

theorem fol_congr (h : Fol x y s u σ) (e : EqOn τ σ (Icc s u)) : Fol x y s u τ :=
  ⟨h.cont.congr e, h.mono.congr e.symm, fun r hr => by rw [e hr]; exact h.pos r hr⟩

/-- The match is unique. -/
theorem fol_unique (hy : ∀ r ∈ Icc s u, LocArc y (σ r)) (h : Fol x y s u σ) (h' : Fol x y s u τ) (h0 : σ s = τ s) : EqOn σ τ (Icc s u) := by
  have hcl : IsClosed ({r | σ r = τ r} ∩ Icc s u) := by
    have := (h.cont.sub h'.cont).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    convert this using 1
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Pi.sub_apply, sub_eq_zero]
    tauto
  refine fun r hr => (hcl.Icc_subset_of_forall_mem_nhdsWithin h0 ?_) hr
  rintro r ⟨hr, hsr⟩
  have hr' : r ∈ Icc s u := ⟨hsr.1, hsr.2.le⟩
  obtain ⟨N, hN, hi⟩ := N28_4Fin.inj_nhds (hy r hr')
  have hle : 𝓝[>] r ≤ 𝓝[Icc s u] r := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hsr.2]
    exact nhdsWithin_mono _ fun q hq => ⟨hsr.1.trans hq.1.le, hq.2⟩
  have e1 := ((h.cont r hr').mono_left hle).eventually_mem hN
  have hr2 : σ r = τ r := hr
  have e2 := ((h'.cont r hr').mono_left hle).eventually_mem (show N ∈ 𝓝 (τ r) from hr2 ▸ hN)
  filter_upwards [e1, e2, Ioc_mem_nhdsGT hsr.2] with q q1 q2 q3
  have hq : q ∈ Icc s u := ⟨hsr.1.trans q3.1.le, q3.2⟩
  exact hi q1 q2 ((h.pos q hq).trans (h'.pos q hq).symm)

/-- **The limit of matched arcs**, if the second path stays away from the points of the first one after the time `M`. -/
theorem fol_lim (hB : ∀ b ∈ B, ∀ a ≤ b, a ∈ B) (ay : ∀ b ∈ B, LocArc y b) (ax : LocArc x U) {M : ℝ} (hM : M ∈ B)
    (stay : ∀ t ∈ B, M < t → y t ∉ x '' Icc s U) (hsU : s < U) (h : ∀ q ∈ Ico s U, Fol x y s q σ ∧ σ q ∈ B) :
    ∃ T ∈ B, Fol x y s U (Function.update σ U T) := by
  have hmono : StrictMonoOn σ (Ico s U) := fun p hp q hq hpq => (h q hq).1.mono ⟨hp.1, hpq.le⟩ ⟨hq.1, le_rfl⟩ hpq
  have hpos : ∀ q ∈ Ico s U, y (σ q) = x q := fun q hq => (h q hq).1.pos q ⟨hq.1, le_rfl⟩
  have hle : ∀ q ∈ Ico s U, σ q ≤ M := fun q hq => not_lt.1 fun hlt => stay _ (h q hq).2 hlt ⟨q, ⟨hq.1, hq.2.le⟩, (hpos q hq).symm⟩
  have hbd : BddAbove (σ '' Ico s U) := ⟨M, by rintro _ ⟨q, hq, rfl⟩; exact hle q hq⟩
  have hnev : (σ '' Ico s U).Nonempty := ⟨_, s, ⟨le_rfl, hsU⟩, rfl⟩
  set T := sSup (σ '' Ico s U) with hTd
  have hTB : T ∈ B := hB M hM T (csSup_le hnev (by rintro _ ⟨q, hq, rfl⟩; exact hle q hq))
  have hIo : Ico s U ∈ 𝓝[<] U := Ico_mem_nhdsLT hsU
  have hT : Tendsto σ (𝓝[<] U) (𝓝 T) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup hnev ha
      filter_upwards [Ico_mem_nhdsLT hq.2] with r hr
      exact haq.trans_le (hmono.monotoneOn hq ⟨hq.1.trans hr.1, hr.2⟩ hr.1)
    · filter_upwards [hIo] with r hr
      exact (le_csSup hbd ⟨r, hr, rfl⟩).trans_lt ha
  have hlt : ∀ q ∈ Ico s U, σ q < T := fun q hq => by
    obtain ⟨r, hqr, hrU⟩ := exists_between hq.2
    exact (hmono hq ⟨hq.1.trans hqr.le, hrU⟩ hqr).trans_le (le_csSup hbd ⟨r, ⟨hq.1.trans hqr.le, hrU⟩, rfl⟩)
  have hyT : y T = x U := by
    have h1 : Tendsto (fun q => y (σ q)) (𝓝[<] U) (𝓝 (y T)) := ((ay T hTB).contAt.tendsto).comp hT
    have h2 : Tendsto x (𝓝[<] U) (𝓝 (x U)) := ax.contAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hIo] with q hq using (hpos q hq).symm
  have hne : ∀ q ∈ Ico s U, Function.update σ U T q = σ q := fun q hq => Function.update_of_ne hq.2.ne _ _
  refine ⟨T, hTB, ?_, ?_, ?_⟩
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · have h1 : ContinuousWithinAt σ (Icc s U) q := by
        obtain ⟨r, hqr, hrU⟩ := exists_between hlt'
        refine ((h r ⟨hq.1.trans hqr.le, hrU⟩).1.cont q ⟨hq.1, hqr.le⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqr)] with p hp hpr using ⟨hp.1, hpr.le⟩
      refine h1.congr_of_eventuallyEq ?_ (Function.update_of_ne hlt'.ne _ _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt')] with p hp
      exact Function.update_of_ne (ne_of_lt hp) _ _
    · have h1 : ContinuousWithinAt (Function.update σ q T) (Iio q) q := by
        rw [continuousWithinAt_update_same]
        exact hT.mono_left (nhdsWithin_mono _ sdiff_subset)
      exact (continuousWithinAt_Iio_iff_Iic.1 h1).mono fun p hp => hp.2
  · intro p hp q hq hpq
    have hpU : p ∈ Ico s U := ⟨hp.1, hpq.trans_le hq.2⟩
    rw [hne p hpU]
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hne q ⟨hq.1, hlt'⟩]; exact hmono hpU ⟨hq.1, hlt'⟩ hpq
    · rw [Function.update_self]; exact hlt p hpU
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hne q ⟨hq.1, hlt'⟩]; exact hpos q ⟨hq.1, hlt'⟩
    · rw [Function.update_self]; exact hyT

/-- **A common arc goes on as long as the first path lives.** -/
theorem fol_go (hA : ∀ b ∈ A, ∀ a ≤ b, a ∈ A) (hB : ∀ b ∈ B, ∀ a ≤ b, a ∈ B) (oB : IsOpen B) (ax : ∀ a ∈ A, LocArc x a) (ay : ∀ b ∈ B, LocArc y b)
    (stay : ∀ U ∈ A, ∃ M ∈ B, ∀ t ∈ B, M < t → y t ∉ x '' Icc s U)
    (keep : ∀ a ∈ A, ∀ b ∈ B, x a = y b → Co (neg x) (neg y) (-a) (-b) → Co x y a b)
    (h : Fol x y s u σ) (hsu : s < u) (hu : σ u ∈ B) (hU : U ∈ A) (huU : u ≤ U) :
    ∃ τ, EqOn τ σ (Icc s u) ∧ Fol x y s U τ ∧ τ U ∈ B := by
  set S : Set ℝ := {v | v ∈ Icc u U ∧ ∃ τ, EqOn τ σ (Icc s u) ∧ Fol x y s v τ ∧ τ v ∈ B} with hS
  have hs0 : s ∈ Icc s u := ⟨le_rfl, hsu.le⟩
  have huS : u ∈ S := ⟨⟨le_rfl, huU⟩, σ, fun _ _ => rfl, h, hu⟩
  have hbd : BddAbove S := ⟨U, fun v hv => hv.1.2⟩
  set V := sSup S with hV
  have huV : u ≤ V := le_csSup hbd huS
  have hVU : V ≤ U := csSup_le ⟨u, huS⟩ fun v hv => hv.1.2
  have hVA : V ∈ A := hA U hU V hVU
  -- the value of the match is the same for all long enough arcs
  have hloc : ∀ {v τ}, Fol x y s v τ → τ v ∈ B → ∀ r ∈ Icc s v, τ r ∈ B ∧ LocArc y (τ r) := fun hf hb r hr => by
    have := hB _ hb _ (hf.maps hr).2
    exact ⟨this, ay _ this⟩
  have hV1 : V ∈ S := by
    rcases huV.eq_or_lt with e | hlt
    · exact e ▸ huS
    have hdn : ∀ q ∈ Ico u V, q ∈ S := fun q hq => by
      obtain ⟨v, ⟨hv, τ, h1, h2, h3⟩, hqv⟩ := exists_lt_of_lt_csSup ⟨u, huS⟩ hq.2
      exact ⟨⟨hq.1, hq.2.le.trans hVU⟩, τ, h1, h2.mono' le_rfl hqv.le, (hloc h2 h3 q ⟨hsu.le.trans hq.1, hqv.le⟩).1⟩
    choose! T hT using fun q (hq : q ∈ Ico u V) => (hdn q hq).2
    let ρ : ℝ → ℝ := fun r => if r ≤ u then σ r else T r r
    have key : ∀ q ∈ Ico u V, EqOn ρ (T q) (Icc s q) := fun q hq r hr => by
      show (if r ≤ u then σ r else T r r) = _
      split_ifs with h1
      · exact ((hT q hq).1 ⟨hr.1, h1⟩).symm
      · have hr' : r ∈ Ico u V := ⟨(not_le.1 h1).le, hr.2.trans_lt hq.2⟩
        refine fol_unique (fun p hp => (hloc (hT r hr').2.1 (hT r hr').2.2 p hp).2) (hT r hr').2.1 ((hT q hq).2.1.mono' le_rfl hr.2) ?_ ⟨hr.1, le_rfl⟩
        rw [(hT r hr').1 hs0, (hT q hq).1 hs0]
    obtain ⟨M, hM, hst⟩ := stay V hVA
    obtain ⟨T', hT', hf⟩ := fol_lim (σ := ρ) hB ay (ax V hVA) hM hst (hsu.trans hlt) fun q hq => by
      have h1 : max q u ∈ Ico u V := ⟨le_max_right _ _, max_lt hq.2 hlt⟩
      refine ⟨fol_congr ((hT _ h1).2.1.mono' le_rfl (le_max_left _ _)) ((key _ h1).mono (Icc_subset_Icc le_rfl (le_max_left _ _))), ?_⟩
      rw [key _ h1 ⟨hq.1, le_max_left _ _⟩]
      exact (hloc (hT _ h1).2.1 (hT _ h1).2.2 q ⟨hq.1, le_max_left _ _⟩).1
    refine ⟨⟨huV, hVU⟩, _, fun r hr => ?_, hf, by rwa [Function.update_self]⟩
    rw [Function.update_of_ne (hr.2.trans_lt hlt).ne]
    exact ite_eq_left hr.2
  obtain ⟨-, τ, h1, h2, h3⟩ := hV1
  rcases hVU.eq_or_lt with e | hlt
  · exact ⟨τ, h1, e ▸ h2, e ▸ h3⟩
  -- the common arc ends before `U`: it goes on
  exfalso
  have hsV : s < V := hsu.trans_le huV
  have hc : Co (neg x) (neg y) (-V) (-τ V) := ⟨-s, by linarith, fun r => -τ (-r), by simp, N28_4Fin.fol_neg h2⟩
  obtain ⟨v, hv, ρ, hρ, hf⟩ := keep V hVA _ h3 (h2.pos V ⟨hsV.le, le_rfl⟩).symm hc
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 oB _ h3
  obtain ⟨v', hv', a1, a2⟩ := hf.short hv (ε := min (ε / 2) (U - V)) (lt_min (by linarith) (by linarith))
  have hf' := hf.mono' le_rfl hv'.2
  have h4 : ρ v' ∈ B := by
    refine hb (Metric.mem_ball.2 ?_)
    have h5 := (hf'.maps (r := v') ⟨hv'.1.le, le_rfl⟩).1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (ε / 2) (U - V)]
  refine absurd (le_csSup hbd (show v' ∈ S from ⟨⟨huV.trans hv'.1.le, by linarith [min_le_right (ε / 2) (U - V)]⟩,
    _, fun r hr => ?_, N28_4Fin.Fol.glue h2 hf' hsV.le hv'.1.le hρ.symm, ?_⟩)) (not_le.2 hv'.1)
  · show (if r ≤ V then τ r else ρ r) = σ r
    rw [ite_eq_left (hr.2.trans huV)]; exact h1 hr
  · show (if v' ≤ V then τ v' else ρ v') ∈ B
    rw [ite_eq_right (not_le.2 hv'.1)]; exact h4

end Go

/-! ### The rays -/

/-- **The nearby rays**, deterministic. -/
theorem short_of {k θ : ℝ} {b : Steps} {z : ℕ → ℂ} {ω : HField}
    (hf : ∀ i, N28_2Fin.Fine (around hWin (z i)) (halfRay k θ b (z i) ω)) (hk : N47_3Fin.Keeps k θ b z ω)
    (hE : ∀ i, ∀ L ⊆ H, IsCompact L → ∃ a ∈ Lv k θ b (z i) ω, ∀ t ∈ Lv k θ b (z i) ω, a < t → Xr k θ b (z i) ω t ∉ L)
    (hc : ∀ j r u v, r < u → u < v → (Passage.ray hWin (z j) (halfRay k θ b (z j) ω) k θ).freshInterval r v →
      ∀ O ∈ 𝓝 ((Passage.ray hWin (z j) (halfRay k θ b (z j) ω) k θ).pos r), ∃ i : {i // i ≠ j},
        (Passage.ray hWin (z j) (halfRay k θ b (z j) ω) k θ).confinedHelper (Passage.ray hWin (z i) (halfRay k θ b (z i) ω) k θ) k r u v O)
    (i : ℕ) {τ : ℝ} (hτ : τ ∈ Lv k θ b (z i) ω) {O : Set ℂ} (hO : O ∈ 𝓝 (Xr k θ b (z i) ω τ)) :
    ∃ j, z j ∈ O ∧ ∃ τ' ∈ Lv k θ b (z j) ω, (∀ r ≤ τ', Xr k θ b (z j) ω r ∈ O) ∧ Germ (Xr k θ b (z i) ω) (Xr k θ b (z j) ω) τ τ' := by
  have hP := fun i => N43_2Fin.path_of_fine (hf i)
  have hdn : ∀ i, ∀ b' ∈ Lv k θ b (z i) ω, ∀ a ≤ b', a ∈ Lv k θ b (z i) ω := fun i b' hb a ha => by
    obtain ⟨n, hn⟩ := hb; exact ⟨n, ha.trans hn⟩
  have hpos : ∀ i, ∀ t ∈ Lv k θ b (z i) ω, (Passage.ray hWin (z i) (halfRay k θ b (z i) ω) k θ).pos t = Xr k θ b (z i) ω t := fun i t ht =>
    (hf i).pos_eq ht
  have harc : ∀ i, ∀ t ∈ Lv k θ b (z i) ω, LocArc (Xr k θ b (z i) ω) t := fun i t ht => by
    obtain ⟨d, hd, h1, h2, h3, -⟩ := ((hf i).isPath (p := .flow k 0 0) (θ := θ) (j := 0)).arc t ht
    exact ⟨d, hd, h2.congr fun r hr => (hpos i r (h1 hr)).symm, h3.congr fun r hr => hpos i r (h1 hr)⟩
  -- a short arc before `τ` in an open part of `O`, and a fresh interval in it
  obtain ⟨O', hO', oO', hxO'⟩ := mem_nhds_iff.1 hO
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 ((harc i τ hτ).contAt.preimage_mem_nhds (oO'.mem_nhds hxO'))
  rw [Real.ball_eq_Ioo] at h1
  obtain ⟨r, v, a1, a2, a3, hfr⟩ := (hf i).exists_fresh (p := .flow k 0 0) (θ := θ) (j := 0) hτ (show τ - ε < τ by linarith)
  have hvL : v ∈ Lv k θ b (z i) ω := hdn i τ hτ v a3.le
  have hrO : (Passage.ray hWin (z i) (halfRay k θ b (z i) ω) k θ).pos r ∈ O' := by
    rw [hpos i r (hdn i v hvL r a2.le)]; exact h1 ⟨a1, by linarith⟩
  obtain ⟨⟨j, hne⟩, s, hs, t, ht, w, hw, htw, he, ⟨hag, -⟩, -, -⟩ := hc i r ((r + v) / 2) v (by linarith) (by linarith) hfr O' (oO'.mem_nhds hrO)
  have hsL : s ∈ Lv k θ b (z i) ω := hdn i v hvL s (by linarith [hs.2])
  have hsv : s < v := by linarith [hs.2]
  have hvs : v ∈ Icc s v := ⟨hsv.le, le_rfl⟩
  have hsub : ∀ (i : ℕ) (p q : ℝ), q ∈ Lv k θ b (z i) ω → Icc p q ⊆ Lv k θ b (z i) ω := fun i p q hq r hr => hdn i q hq r hr.2
  have hcong : ∀ (i : ℕ) (p q : ℝ), p < q → q ∈ Lv k θ b (z i) ω → (Passage.ray hWin (z i) (halfRay k θ b (z i) ω) k θ).piece p q =
      N28_2Fin.arc (Xr k θ b (z i) ω) p q := fun i p q hpq hq => by
    refine N1_2.ofFun_congr fun r hr => congrArg pt (hpos i _ (hdn i q hq _ ?_))
    nlinarith [hr.2, hr.1]
  have hcts : ∀ (i : ℕ) (p q : ℝ), q ∈ Lv k θ b (z i) ω → ContinuousOn (Xr k θ b (z i) ω) (Icc p q) := fun i p q hq r hr =>
    (harc i r (hsub i p q hq hr)).contAt.continuousWithinAt
  change (Passage.ray hWin (z i) (halfRay k θ b (z i) ω) k θ).piece s v = (Passage.ray hWin (z j) (halfRay k θ b (z j) ω) k θ).piece t w at hag
  rw [hcong i s v hsv hvL, hcong j t w htw hw] at hag
  have hstart : Xr k θ b (z i) ω s = Xr k θ b (z j) ω t := by
    have h2 := congrArg Curve.start hag
    rw [N28_2Fin.arc_eq hsv.le (hcts i s v hvL), N28_2Fin.arc_eq htw.le (hcts j t w hw), N4_3Rep.start_ofRaw, N4_3Rep.start_ofRaw] at h2
    have h3 : pt (Xr k θ b (z i) ω (s + (v - s) * 0)) = pt (Xr k θ b (z j) ω (t + (w - t) * 0)) := h2
    rw [mul_zero, add_zero, mul_zero, add_zero] at h3
    exact OnePoint.coe_injective h3
  obtain ⟨u, hu, σ, hσ, hσw, hF⟩ := N28_2Fin.fol_of_arc (harc i s hsL) (harc j t ht) hstart hsv htw (hcts i s v hvL) (hcts j t w hw) hag
  -- it goes on, past the time `τ`
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hP i).op τ hτ
  rw [Real.ball_eq_Ioo] at hb
  set U := τ + min (δ / 2) (ε / 2) with hUd
  have hm : 0 < min (δ / 2) (ε / 2) := lt_min (by linarith) (by linarith)
  have hUL : U ∈ Lv k θ b (z i) ω := hb ⟨by linarith, by linarith [min_le_left (δ / 2) (ε / 2)]⟩
  obtain ⟨ρ, h2, h3, h4⟩ := fol_go (hdn i) (hdn j) (hP j).op (harc i) (harc j) (s := s) (fun V hV => by
      obtain ⟨M, hM, h5⟩ := hE j (Xr k θ b (z i) ω '' Icc s V) (by rintro _ ⟨r, hr, rfl⟩; exact (hP i).maps (hsub i s V hV hr))
        (isCompact_Icc.image_of_continuousOn (hcts i s V hV))
      exact ⟨M, hM, h5⟩) (fun a ha b' hb' e hc' => hk j i a ha b' hb' e hc') hF hu.1 (hdn j w hw _ hσw) hUL (by linarith [hu.2])
  have hρs : ρ s = t := by rw [h2 ⟨le_rfl, hu.1.le⟩, hσ]
  have hτI : τ ∈ Icc s U := ⟨by linarith, by linarith⟩
  have hsX : ∀ r ∈ Icc s τ, Xr k θ b (z i) ω r ∈ O := fun r hr => hO' (h1 ⟨by linarith [hr.1, hs.1], by linarith [hr.2]⟩)
  refine ⟨j, ?_, ρ τ, hdn j _ h4 _ (h3.maps hτI).2, fun r hr => ?_, min (τ - s) (min (δ / 2) (ε / 2)), lt_min (by linarith) hm, ρ, rfl,
    h3.mono' (by linarith [min_le_left (τ - s) (min (δ / 2) (ε / 2))]) (by linarith [min_le_right (τ - s) (min (δ / 2) (ε / 2))])⟩
  · refine hO' (he ?_)
    obtain ⟨n, hn⟩ := ht
    obtain ⟨hβ, -⟩ := N43_2Fin.trk_fine (hf j) n
    refine mem_closure_of_tendsto hβ.bot ?_
    filter_upwards [Iic_mem_atBot t] with r hr
    exact ⟨r, ⟨hdn j t ⟨n, hn⟩ r hr, hr⟩, hpos j r (hdn j t ⟨n, hn⟩ r hr)⟩
  · rcases le_total r t with h5 | h5
    · refine hO' (he (subset_closure ⟨r, ⟨hdn j t ht r h5, h5⟩, hpos j r (hdn j t ht r h5)⟩))
    · have h6 := intermediate_value_Icc hτI.1 (h3.cont.mono (Icc_subset_Icc le_rfl hτI.2))
      rw [hρs] at h6
      obtain ⟨p, hp, rfl⟩ := h6 ⟨h5, hr⟩
      rw [h3.pos p ⟨hp.1, hp.2.trans hτI.2⟩]
      exact hsX p hp

/-- **`RayStep`.** -/
theorem rayStep : RayStep := by
  intro K w hK hw z hz
  have hk := N47_2Fin.dual_flowing hK.1
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have hb := N47_2Fin.outerSteps_valid K w
  have hall : ∀ᵐ h ∂(w.outerSteps K).law, ∀ s : Side, (∀ i, N64_3Fin.Good (dual K) s.θ (w.outerSteps K) (z i) h) ∧
      (∀ i, N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) h)) ∧
      (∀ i, ∀ L ⊆ H, IsCompact L → ∃ a ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) h, ∀ t ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) h, a < t →
        Xr (dual K) s.θ (w.outerSteps K) (z i) h t ∉ L) ∧
      ∀ j r u v, r < u → u < v → (Passage.ray hWin (z j) (halfRay (dual K) s.θ (w.outerSteps K) (z j) h) (dual K) s.θ).freshInterval r v →
        ∀ O ∈ 𝓝 ((Passage.ray hWin (z j) (halfRay (dual K) s.θ (w.outerSteps K) (z j) h) (dual K) s.θ).pos r), ∃ i : {i // i ≠ j},
          (Passage.ray hWin (z j) (halfRay (dual K) s.θ (w.outerSteps K) (z j) h) (dual K) s.θ).confinedHelper
            (Passage.ray hWin (z i) (halfRay (dual K) s.θ (w.outerSteps K) (z i) h) (dual K) s.θ) (dual K) r u v O := by
    refine ae_all_iff.2 fun s => ?_
    have h4 := ae_all_iff.2 fun j => N27_5Fin.ae_confined (N27_5Closed.shortHelpers hk) (ordinary_half hk hb hzH s.θ) hz j
    filter_upwards [ae_all_iff.2 fun i => N64_3Fin.ae_good (θ := s.θ) hk hb (hzH i), ae_all_iff.2 fun i => N43_2Fin.ae_fine_half (θ := s.θ) hk hb (hzH i),
      ae_all_iff.2 fun i => N43_2Fin.ae_escape (θ := s.θ) N31_2Fin.n31_2 hk hb (hzH i), h4] with h h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  rw [← N56_9Fin.out_law] at hall
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable hall, ae_all_iff.2 fun s : Side => N47_3Fin.ae_keeps (w := w) hK.1 hz s.θ]
    with g h1 h2
  exact ⟨fun i s => (h1 s).1 i, fun i j s τ hτ τ' hτ' e hc => h2 s j i τ hτ τ' hτ' e hc,
    fun i s τ hτ O hO => short_of (h1 s).2.1 (h2 s) (h1 s).2.2.1 (h1 s).2.2.2 i hτ hO⟩

end IGBlueprint.Lib.N65_4Fin
