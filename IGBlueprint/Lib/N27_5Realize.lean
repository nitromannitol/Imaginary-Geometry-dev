import IGBlueprint.Lib.N27_5CaptureDefs
import IGBlueprint.Lib.N27_5_Recruit
import IGBlueprint.Lib.N27_5SitesBorel
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N1_2Restart

/-! The helper rays reproduce every admissible passage (Node 27.5, capture). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

variable {k : ℝ} {R : Test}

/-- An injective passage piece is a simple nontrivial curve. -/
theorem piece_simple (a : Passage) {l r : ℝ} (hlr : l < r)
    (hc : ContinuousOn a.pos (Icc l r)) (hi : InjOn a.pos (Icc l r)) :
    (a.piece l r).Simple ∧ (a.piece l r).Nontrivial := by
  have hmem : ∀ u : unitInterval, l + (r - l) * (u : ℝ) ∈ Icc l r := by
    intro u
    have h0 := u.2.1
    have h1 := u.2.2
    constructor
    · nlinarith
    · nlinarith
  have hpos : Continuous fun u : unitInterval => a.pos (l + (r - l) * (u : ℝ)) :=
    hc.comp_continuous (by fun_prop) hmem
  have hq : Continuous fun u : unitInterval => pt (a.pos (l + (r - l) * (u : ℝ))) :=
    OnePoint.continuous_coe.comp hpos
  set q : RawCurve := ⟨_, hq⟩ with hqdef
  have he : a.piece l r = Curve.ofRaw q := N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  have hqi : Function.Injective q := by
    intro u v huv
    have h := hi (hmem u) (hmem v) (OnePoint.coe_injective huv)
    have h' : (r - l) * (u : ℝ) = (r - l) * (v : ℝ) := by linarith
    exact Subtype.ext (mul_left_cancel₀ (sub_pos.2 hlr).ne' h')
  rw [he]
  refine ⟨N4_5B.simple_ofRaw hqi, ?_⟩
  show (Curve.ofRaw q).trace.Nontrivial
  rw [N19_2.trace_ofRaw]
  exact ⟨q 0, mem_range_self _, q 1, mem_range_self _, fun h => zero_ne_one (hqi h)⟩

/-- At one helper site the test is read off the common law of the helper rays. -/
theorem site_read (hr : Sites k R) {D U : Window} (hD : Disk D) (hU : Disk U)
    (hDU : insideCompactly D U) {z : List2} {θ : Fin 2 → ℝ}
    {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw}
    (he : Ensemble k U z θ μ Q) (i : Fin 2) (j : ℕ) (hz : z i j ∈ points D) :
    ∀ᵐ f ∂diskLaw0 U, ∃ C : Ray → OpenPath, Measurable C ∧ ∃ ν : Measure OpenPath,
      (∀ n, ∀ᵐ y ∂Q f, C (y (i,j,n)) = Ray.code (around U (z i j)) (y (i,j,n))) ∧
      (∀ n B, MeasurableSet B → Q f {y | C (y (i,j,n)) ∈ B} = ν B) ∧
      ∀ J : Curve, J.Simple → J.Nontrivial →
        (R D (shift (restrictField D f) (θ i * chi k)) (z i j) J ↔
          0 < ν {a | ∃ e, Runs D ((a e).map (translate (z i j))) J}) := by
  obtain ⟨hfam, hQ, hμ, -⟩ := he
  haveI : IsMarkovKernel Q := hQ
  have hzU : z i j ∈ points U := hDU.2 (subset_closure hz)
  set w := z i j with hw
  set W := around U w with hW
  set c := θ i * chi k with hc
  set m : Fld U → Fld W := moveField W w c with hm
  set m' : Fld W → Fld U := moveField U (-w) (-c) with hm'
  have hUtop : U ≠ ⊤ := by
    obtain ⟨p, ρ, -, hball⟩ := hU
    intro h
    have hb : Bornology.IsBounded (points U) := by rw [hball]; exact Metric.isBounded_ball
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℝ ℂ (show Bornology.IsBounded (univ : Set ℂ) from hb)
  have hWp : points W = {x | x + w ∈ points U} := by
    rw [hW, around, if_neg hUtop]
    have hop : IsOpen {x : ℂ | x + w ∈ points U} :=
      U.isOpen.preimage (by fun_prop)
    exact hop.interior_eq
  have hWU : MapsTo (fun x => x + w) (points W) (points U) := fun x hx => by
    rw [hWp] at hx; exact hx
  have hUW : MapsTo (fun x => x + -w) (points U) (points W) := fun x hx => by
    rw [hWp]; simpa using hx
  have hmm : Measurable m := N25_1.measurable_moveField w c hWU
  have hmm' : Measurable m' := N25_1.measurable_moveField (-w) (-c) hUW
  have hinv : ∀ f, m' (m f) = f := fun f => N25_1.moveField_inv w c hWU hUW f
  have hfst : μ.map Prod.fst = diskLaw0 U := hfam.2.2.2.1.2.trans (if_neg hUtop)
  set μW := maximal (.flow k 0 0) W (fun _ => c) with hμW
  set Φ : Fld U × Draw → Ray × Fld W := fun x => (x.2 (i,j,0), m x.1) with hΦ
  have hΦn : ∀ n, Measurable fun x : Fld U × Draw => (x.2 (i,j,n), m x.1) := fun n =>
    ((measurable_pi_apply _).comp measurable_snd).prodMk (hmm.comp measurable_fst)
  have hlaw : ∀ n, μ.map (fun x : Fld U × Draw => (x.2 (i,j,n), m x.1)) = μW := by
    intro n
    have hs := (hfam.2.2.2.2.1 (i,j,n)).2.2
    dsimp only at hs
    rw [if_neg (show (Background.proper U fun _ => (0:ℝ)).U ≠ ⊤ from hUtop)] at hs
    have h := hs.2
    have e : (fun x : ℂ => (Background.proper U fun _ => (0:ℝ)).m (x + w)
        + θ i * (Seed.flow k 0 0).σ) = fun _ => c := by
      funext x
      show 0 + θ i * chi k = c
      rw [zero_add]
    rw [e] at h
    exact h
  obtain ⟨K, hG, hiff⟩ := hr.2 U D hU hD hDU w hz (θ i)
  obtain ⟨-, hGm, hKm, hKp, hdis⟩ := hG
  set Cw := hGm.mk _ with hCw
  have hCwm : Measurable Cw := hGm.measurable_mk
  have hCwe : (fun p : Ray × Fld W => Ray.code W p.1) =ᵐ[μW] Cw := hGm.ae_eq_mk
  have hsnd : μW.map Prod.snd = (diskLaw0 U).map m := by
    rw [← hlaw 0, Measure.map_map measurable_snd (hΦn 0), ← hfst,
      Measure.map_map hmm measurable_fst]
    rfl
  set K0 := hKm.mk K with hK0
  have hK0m : Measurable K0 := hKm.measurable_mk
  let K1 : Fld W → Measure OpenPath := fun g =>
    if K0 g univ = 1 then K0 g else Measure.dirac default
  have hK1m : Measurable K1 :=
    Measurable.ite (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hK0m)
      measurable_const) hK0m measurable_const
  have hK1p : ∀ g, IsProbabilityMeasure (K1 g) := by
    intro g
    dsimp only [K1]
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance
  have hKK : ∀ᵐ g ∂μW.map Prod.snd, K g = K1 g := by
    filter_upwards [hKm.ae_eq_mk, hKp] with g h1 h2
    have h1' : K g = K0 g := h1
    have h3 : K0 g univ = 1 := by
      rw [← h1']; exact h2.measure_univ
    dsimp only [K1]
    rw [if_pos h3]
    exact h1'
  let κ2 : Kernel (Fld U) OpenPath := ⟨fun f => K1 (m f), hK1m.comp hmm⟩
  haveI : IsMarkovKernel κ2 := ⟨fun f => hK1p (m f)⟩
  have hhm : ∀ n, Measurable fun p : Fld U × Draw => Cw (p.2 (i,j,n), m p.1) := fun n =>
    hCwm.comp (hΦn n)
  let κ1 : ℕ → Kernel (Fld U) OpenPath := fun n =>
    (Kernel.id.prod Q).map (fun p : Fld U × Draw => Cw (p.2 (i,j,n), m p.1))
  have hκ1 : ∀ n f (B : Set OpenPath), MeasurableSet B →
      κ1 n f B = Q f {y | Cw (y (i,j,n), m f) ∈ B} := by
    intro n f B hB
    dsimp only [κ1]
    rw [Kernel.map_apply' _ (hhm n) _ hB, Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod, Measure.map_apply measurable_prodMk_left ((hhm n) hB)]
    rfl
  have hfin : IsProbabilityMeasure (diskLaw0 U) := by
    have hUa : LQGMetric.ZBAdmissible U := by
      obtain ⟨p, ρ, -, hball⟩ := hU
      exact LQGMetric.zbAdmissible_of_isBounded
        (show Bornology.IsBounded (points U) by rw [hball]; exact Metric.isBounded_ball)
    exact N25_2.isProbabilityMeasure_gffLaw hUa (locallyIntegrableOn_const 0)
  have heq : ∀ n, κ1 n =ᵐ[diskLaw0 U] κ2 := by
    intro n
    haveI : IsMarkovKernel (κ1 n) := Kernel.IsMarkovKernel.map _ (hhm n)
    refine Kernel.ae_eq_of_compProd_eq ?_
    refine Measure.ext_prod fun {S B} hS hB => ?_
    rw [Measure.compProd_apply_prod hS hB, Measure.compProd_apply_prod hS hB]
    have hL : ∫⁻ f in S, κ1 n f B ∂diskLaw0 U =
        μ {x | x.1 ∈ S ∧ Cw (x.2 (i,j,n), m x.1) ∈ B} := by
      have e : {x : Fld U × Draw | x.1 ∈ S ∧ Cw (x.2 (i,j,n), m x.1) ∈ B} =
          (S ×ˢ univ) ∩ (fun p : Fld U × Draw => Cw (p.2 (i,j,n), m p.1)) ⁻¹' B := by
        ext x; simp
      rw [e, hμ, Measure.compProd_apply ((hS.prod MeasurableSet.univ).inter ((hhm n) hB)),
        ← lintegral_indicator hS]
      refine lintegral_congr fun f => ?_
      by_cases hf : f ∈ S
      · rw [indicator_of_mem hf, hκ1 n f B hB]
        congr 1
        ext y
        simp [hf]
      · rw [indicator_of_notMem hf]
        symm
        convert measure_empty (μ := Q f)
        ext y
        simp [hf]
    have hT : MeasurableSet (m' ⁻¹' S) := hmm' hS
    have hR : μ {x | x.1 ∈ S ∧ Cw (x.2 (i,j,n), m x.1) ∈ B} =
        ∫⁻ f in S, K1 (m f) B ∂diskLaw0 U := by
      have h1 : μ {x | x.1 ∈ S ∧ Cw (x.2 (i,j,n), m x.1) ∈ B} =
          μW {p | m' p.2 ∈ S ∧ Cw p ∈ B} := by
        rw [← hlaw n, Measure.map_apply (hΦn n)]
        · congr 1
          ext x
          simp [hinv]
        · exact (measurable_snd hT).inter (hCwm hB)
      have h2 : μW {p | m' p.2 ∈ S ∧ Cw p ∈ B} =
          μW {p | p.2 ∈ m' ⁻¹' S ∧ Ray.code W p.1 ∈ B} := by
        refine measure_congr ?_
        filter_upwards [hCwe] with p hp
        show (m' p.2 ∈ S ∧ Cw p ∈ B) = (m' p.2 ∈ S ∧ Ray.code W p.1 ∈ B)
        rw [← hp]
      have h3 := hdis (m' ⁻¹' S) B hT hB
      have h4 : ∫⁻ p in Prod.snd ⁻¹' (m' ⁻¹' S), K p.2 B ∂μW =
          ∫⁻ g in m' ⁻¹' S, K1 g B ∂(μW.map Prod.snd) := by
        have hae : ∀ᵐ g ∂μW.map Prod.snd, K g B = K1 g B := by
          filter_upwards [hKK] with g hg
          rw [hg]
        rw [setLIntegral_map (f := fun g => K1 g B) hT
          (by exact (Measure.measurable_coe hB).comp hK1m) measurable_snd]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        exact ae_of_ae_map measurable_snd.aemeasurable hae
      have h5 : ∫⁻ g in m' ⁻¹' S, K1 g B ∂(μW.map Prod.snd) =
          ∫⁻ f in S, K1 (m f) B ∂diskLaw0 U := by
        rw [hsnd, setLIntegral_map (f := fun g => K1 g B) (g := m) hT
          (by exact (Measure.measurable_coe hB).comp hK1m) hmm]
        have e : m ⁻¹' (m' ⁻¹' S) = S := by
          ext f; simp [hinv]
        rw [e]
      rw [h1, h2]
      exact h3.trans (h4.trans h5)
    exact hL.trans hR
  have hcode : ∀ n, ∀ᵐ f ∂diskLaw0 U, ∀ᵐ y ∂Q f,
      Cw (y (i,j,n), m f) = Ray.code W (y (i,j,n)) := by
    intro n
    have h1 : ∀ᵐ x ∂μ, Ray.code W (x.2 (i,j,n)) = Cw (x.2 (i,j,n), m x.1) := by
      have h := hCwe
      rw [← hlaw n] at h
      exact ae_of_ae_map (hΦn n).aemeasurable h
    rw [hμ] at h1
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with f hf
    filter_upwards [hf] with y hy
    exact hy.symm
  have hiff' : ∀ᵐ f ∂diskLaw0 U, K (m f) = K1 (m f) ∧ ∀ J : Curve, J.Simple → J.Nontrivial →
      (R D (moveField D (-w) 0 (m f)) w J ↔
        0 < K (m f) {a | ∃ e, Runs D ((a e).map (translate w)) J}) := by
    have h := hKK.and hiff
    rw [hsnd] at h
    exact ae_of_ae_map hmm.aemeasurable h
  have hmove : ∀ f, moveField D (-w) 0 (m f) = shift (restrictField D f) c := by
    intro f
    have hDU' : D ≤ U := fun x hx => hDU.2 (subset_closure hx)
    have hDW : MapsTo (fun x => x + -w) (points D) (points W) := fun x hx =>
      hUW (hDU' hx)
    have h := N4_6FieldCompose.pullAdd_comp (U := U) (V := W) (W := D)
      (f := fun x => x + w) (g := fun x => x + -w) (a := fun _ => c) (b := fun _ => 0)
      (differentiableOn_id.add (differentiableOn_const w))
      (fun _ _ _ _ h => add_right_cancel h) hWU continuousOn_const
      (differentiableOn_id.add (differentiableOn_const (-w)))
      (fun _ _ _ _ h => add_right_cancel h) hDW continuousOn_const f
    have e1 : ((fun x => x + w) ∘ fun x : ℂ => x + -w) = id := by
      funext x; simp
    rw [e1] at h
    refine h.trans (N25_2Pin.fld_ext fun φ => ?_)
    rw [N27_1.Q025.Items.Transfer.pullAdd_id_apply hDU' (by fun_prop) f φ,
      N25_2Pin.shift_apply, N2_3R.restrictField_apply hDU']
    simp only [add_zero]
    rw [integral_const_mul]
    rfl
  have hcodes : ∀ᵐ f ∂diskLaw0 U, ∀ n, ∀ᵐ y ∂Q f,
      Cw (y (i,j,n), m f) = Ray.code W (y (i,j,n)) := ae_all_iff.2 hcode
  have heqs : ∀ᵐ f ∂diskLaw0 U, ∀ n, κ1 n f = κ2 f := ae_all_iff.2 heq
  filter_upwards [hcodes, heqs, hiff'] with f h1 h2 h3
  refine ⟨fun γ => Cw (γ, m f), hCwm.comp measurable_prodMk_right, K1 (m f), h1, ?_, ?_⟩
  · intro n B hB
    rw [← hκ1 n f B hB, h2 n]
    rfl
  · intro J hJ hJn
    rw [← hmove f, ← h3.1]
    exact h3.2 J hJ hJn

/-- Every admissible passage which the test sees is reproduced by a helper ray. -/
theorem realizeLists (_hk : flowing k) (hr : Sites k R) {D U : Window}
    (hD : Disk D) (hU : Disk U) (hDU : insideCompactly D U)
    {z : List2} {θ : Fin 2 → ℝ} {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw}
    (he : Ensemble k U z θ μ Q) (i : Fin 2) :
    ∀ᵐ f ∂diskLaw0 U, ∀ a : Passage, ContinuousOn a.pos a.I →
      -a.offset = θ i * chi k →
      ∀ᵐ y ∂Q f, ∀ s, OnList R (restrictField D f) a s (z i) →
        Appears D U (z i) y i a s := by
  have hQ : IsMarkovKernel Q := he.2.1
  have hsite : ∀ j, ∀ᵐ f ∂diskLaw0 U, z i j ∈ points D →
      ∃ C : Ray → OpenPath, Measurable C ∧ ∃ ν : Measure OpenPath,
        (∀ n, ∀ᵐ y ∂Q f, C (y (i,j,n)) = Ray.code (around U (z i j)) (y (i,j,n))) ∧
        (∀ n B, MeasurableSet B → Q f {y | C (y (i,j,n)) ∈ B} = ν B) ∧
        ∀ J : Curve, J.Simple → J.Nontrivial →
          (R D (shift (restrictField D f) (θ i * chi k)) (z i j) J ↔
            0 < ν {a | ∃ e, Runs D ((a e).map (translate (z i j))) J}) := by
    intro j
    by_cases h : z i j ∈ points D
    · filter_upwards [site_read hr hD hU hDU he i j h] with f hf _
      exact hf
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [ae_all_iff.2 hsite, he.2.2.2] with f hf hind
  intro a hac hoff
  have key : ∀ᵐ y ∂Q f, ∀ (l r : ℚ) (j : ℕ), (l:ℝ) < r → Icc (l:ℝ) r ⊆ a.I →
      InjOn a.pos (Icc (l:ℝ) r) → z i j ∈ points D →
      R D (shift (restrictField D f) (θ i * chi k)) (z i j) (a.piece l r) →
      ∃ n e : ℕ, Runs D (Ray.geometry U (z i j) (y (i,j,n)) e) (a.piece l r) := by
    refine ae_all_iff.2 fun l => ae_all_iff.2 fun r => ae_all_iff.2 fun j => ?_
    simp only [eventually_imp_distrib_left]
    intro hlr hI hinj hzj hR
    obtain ⟨C, hC, ν, hcode, hdist, hiff⟩ := hf j hzj
    obtain ⟨hJ, hJn⟩ := piece_simple a hlr (hac.mono hI) hinj
    set BJ : Set OpenPath := {p | ∃ e, Runs D ((p e).map (translate (z i j))) (a.piece l r)}
      with hBJ
    have hBm : MeasurableSet BJ := by
      have e : BJ = ⋃ e : ℕ, (fun p : OpenPath => (p e, z i j, a.piece l r)) ⁻¹'
          {x : Curve × ℂ × Curve |
            x.2.2.Simple ∧ Runs D (x.1.map (translate x.2.1)) x.2.2} := by
        ext p
        simp [hBJ, hJ]
      rw [e]
      exact MeasurableSet.iUnion fun e => (measurableSet_runs D).preimage
        ((measurable_pi_apply e).prodMk measurable_const)
    have hpos : 0 < ν BJ := (hiff _ hJ hJn).1 hR
    have hrec := recruit (Q := Q f) (ι := Lab) (Y := Ray) hind
      (f := fun n => (i,j,n)) (fun a b h => by simpa using h)
      (B := C ⁻¹' BJ) (hC hBm) hpos (fun n => hdist n BJ hBm)
    filter_upwards [hrec, ae_all_iff.2 hcode] with y hy hc
    obtain ⟨n, hn⟩ := hy
    have hn' : C (y (i,j,n)) ∈ BJ := hn
    rw [hc n] at hn'
    obtain ⟨e, h⟩ := hn'
    exact ⟨n, e, h⟩
  filter_upwards [key] with y hy
  intro s hs
  obtain ⟨l, r, hls, hsr, hI, -, hinj, j, hzj, hR⟩ := hs
  rw [hoff] at hR
  obtain ⟨n, e, h⟩ := hy l r j (hls.trans hsr) hI hinj hzj hR
  exact ⟨l, r, hls, hsr, hI, hinj, j, n, e, h⟩

end IGBlueprint.Lib.N27_5
