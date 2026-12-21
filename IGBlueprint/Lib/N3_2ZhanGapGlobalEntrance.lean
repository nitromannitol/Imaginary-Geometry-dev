import IGBlueprint.Lib.N3_2ZhanGlobalPositive
import IGBlueprint.Lib.N3_2ZhanGapSplice
import IGBlueprint.Lib.N3_2ZhanGapGlobalDrift
import InteractingSLE.Spec.Supplement.LP4HalfBallFuture

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.LP.LP4HB

/-- Extend a genuine short zero-seed entrance to all times. Restart
at a deterministic sequence decreasing to zero, using the same Brownian
increments and actual random separated marks. The positive pathwise
uniqueness theorem makes all sufficiently early extensions coincide. -/
theorem exists_intermediate_global_from_entrance {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B X D : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω,Continuous (B · ω)) (hB0 : ∀ ω,B 0 ω=0)
    (hXm : ∀ t,Measurable[𝓕 t] (X t)) (hDm : ∀ t,Measurable[𝓕 t] (D t))
    {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hLoc : ∀ᵐ ω ∂P,∃ T : ℝ≥0,0<T ∧
      IntermediateGapOn k ρ T (fun t=>B t.toNNReal ω) (fun t=>X t.toNNReal ω) (fun t=>D t.toNNReal ω)) :
    ∃ X' D' : ℝ≥0 → Ω → ℝ,(∀ t,Measurable[𝓕 t] (X' t)) ∧ (∀ t,Measurable[𝓕 t] (D' t)) ∧
      ∀ᵐ ω ∂P,X' 0 ω=X 0 ω ∧ D' 0 ω=D 0 ω ∧
        (∀ T : ℝ≥0,IntermediateGapOn k ρ T (fun t=>B t.toNNReal ω) (fun t=>X' t.toNNReal ω) (fun t=>D' t.toNNReal ω)) := by
  classical
  let a (n : ℕ) : ℝ≥0 := 1/(n+1:ℝ≥0)
  have ha (n : ℕ) : 0<a n := by dsimp [a]; positivity
  let seedX (n : ℕ) (ω : Ω) := if 0<X (a n) ω then X (a n) ω else 1
  let seedD (n : ℕ) (ω : Ω) := if 0<D (a n) ω then D (a n) ω else 1
  let β (n : ℕ) (t : ℝ≥0) (ω : Ω) := B (a n+t) ω-B (a n) ω
  have hβ (n : ℕ) : IsFilteredBrownianReal (shiftFiltration 𝓕 (a n)) (β n) P := isFilteredBrownianReal_shift hB _
  have hβc (n : ℕ) (ω : Ω) : Continuous (β n · ω) :=
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hβ0 (n : ℕ) (ω : Ω) : β n 0 ω=0 := by simp [β]
  have hxm (n : ℕ) : Measurable[shiftFiltration 𝓕 (a n) 0] (seedX n) := by
    change Measurable[𝓕 (a n+0)] (seedX n)
    rw [add_zero]
    exact Measurable.ite (measurableSet_lt measurable_const (hXm _)) (hXm _) measurable_const
  have hdm (n : ℕ) : Measurable[shiftFiltration 𝓕 (a n) 0] (seedD n) := by
    change Measurable[𝓕 (a n+0)] (seedD n)
    rw [add_zero]
    exact Measurable.ite (measurableSet_lt measurable_const (hDm _)) (hDm _) measurable_const
  have hp (n : ℕ) : ∀ᵐ ω ∂P,0<seedX n ω ∧ 0<seedD n ω := ae_of_all _ fun ω=>by
    constructor
    · unfold seedX; split <;> positivity
    · unfold seedD; split <;> positivity
  choose U V hUm hVm hUV using fun n=>exists_intermediate_random_positive_evolution
    (hβ n) (hβc n) (hβ0 n) hk hk4 hρ (hxm n) (hdm n) (hp n)
  let Xn (n : ℕ) (t : ℝ) (ω : Ω) := if t≤(a n:ℝ) then X t.toNNReal ω else U n (t-(a n:ℝ)).toNNReal ω
  let Dn (n : ℕ) (t : ℝ) (ω : Ω) := if t≤(a n:ℝ) then D t.toNNReal ω else V n (t-(a n:ℝ)).toNNReal ω
  have hXn (n : ℕ) (t : ℝ≥0) : Measurable[𝓕 t] (Xn n t) := by
    by_cases ht : t≤a n
    · simpa [Xn,ht] using hXm t
    · have h := hUm n (t-(a n:ℝ)).toNNReal
      change Measurable[𝓕 (a n+(t-(a n:ℝ)).toNNReal)] (U n (t-(a n:ℝ)).toNNReal) at h
      have he : a n+(t-(a n:ℝ)).toNNReal=t := by
        apply NNReal.eq
        rw [NNReal.coe_add,Real.coe_toNNReal _ (sub_nonneg.mpr (by exact_mod_cast le_of_not_ge ht))]
        ring
      rw [he] at h
      simpa [Xn,ht] using h
  have hDn (n : ℕ) (t : ℝ≥0) : Measurable[𝓕 t] (Dn n t) := by
    by_cases ht : t≤a n
    · simpa [Dn,ht] using hDm t
    · have h := hVm n (t-(a n:ℝ)).toNNReal
      change Measurable[𝓕 (a n+(t-(a n:ℝ)).toNNReal)] (V n (t-(a n:ℝ)).toNNReal) at h
      have he : a n+(t-(a n:ℝ)).toNNReal=t := by
        apply NNReal.eq
        rw [NNReal.coe_add,Real.coe_toNNReal _ (sub_nonneg.mpr (by exact_mod_cast le_of_not_ge ht))]
        ring
      rw [he] at h
      simpa [Dn,ht] using h
  let X' (t : ℝ≥0) (ω : Ω) := limsup (fun n=>Xn n t ω) atTop
  let D' (t : ℝ≥0) (ω : Ω) := limsup (fun n=>Dn n t ω) atTop
  refine ⟨X',D',fun t=>Measurable.limsup fun n=>hXn n t,fun t=>Measurable.limsup fun n=>hDn n t,?_⟩
  filter_upwards [hLoc,ae_all_iff.2 hUV] with ω ⟨T₀,hT₀,hL⟩ hUVω
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hT₀
  have haT (n : ℕ) (hn : N≤n) : a n≤T₀ := by
    apply le_trans _ hN.le
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  let w : ℝ → ℝ := fun t=>B t.toNNReal ω
  have hw : Continuous w := (hBc ω).comp continuous_real_toNNReal
  have hL' (n : ℕ) (hn : N≤n) : IntermediateGapOn k ρ (a n) w
      (fun t=>X t.toNNReal ω) (fun t=>D t.toNNReal ω) :=
    hL.restrict (a n).2 (by exact_mod_cast haT n hn)
  have hseed (n : ℕ) (hn : N≤n) : seedX n ω=X (a n) ω ∧ seedD n ω=D (a n) ω := by
    have hpx := hL.strictX (a n) ⟨by exact_mod_cast ha n,by exact_mod_cast haT n hn⟩
    have hpd := hL.posD (a n) ⟨(a n).2,by exact_mod_cast haT n hn⟩
    simp only [Real.toNNReal_coe] at hpx hpd
    simp [seedX,seedD,hpx,hpd]
  have hTail (n : ℕ) (S : ℝ) (hS : 0≤S) :
      IntermediateGapOn k ρ S (fun t=>w ((a n:ℝ)+t)-w (a n))
        (fun t=>U n t.toNNReal ω) (fun t=>V n t.toNNReal ω) := by
    obtain ⟨hUc,hVc,hp,hUe,hVe⟩ := hUVω n
    have hU0 : U n 0 ω=seedX n ω := by simpa [hβ0] using hUe 0
    have hV0 : V n 0 ω=seedD n ω := by simpa using hVe 0
    apply intermediateGapOn_of_positive hk hk4 hρ hS
      (hUc.comp continuous_real_toNNReal).continuousOn (hVc.comp continuous_real_toNNReal).continuousOn (fun t _=>hp _)
    · intro t ht
      have ht' : ((a n:ℝ)+t).toNNReal=a n+t.toNNReal := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (add_nonneg (a n).coe_nonneg ht.1),NNReal.coe_add,Real.coe_toNNReal _ ht.1]
      simpa [Real.coe_toNNReal _ ht.1,hU0,β,w,ht'] using hUe t.toNNReal
    · intro t ht
      simpa [Real.coe_toNNReal _ ht.1,hV0] using hVe t.toNNReal
  have hCand (n : ℕ) (hn : N≤n) (T : ℝ) (hT : 0≤T) :
      IntermediateGapOn k ρ T w (Xn n · ω) (Dn n · ω) := by
    have hT' : (a n:ℝ)≤max T (a n:ℝ) := le_max_right _ _
    have htail := hTail n (max T (a n:ℝ)-(a n:ℝ)) (sub_nonneg.mpr hT')
    have hU0 : U n 0 ω=seedX n ω := by simpa [hβ0] using (hUVω n).2.2.2.1 0
    have hV0 : V n 0 ω=seedD n ω := by simpa using (hUVω n).2.2.2.2 0
    have hseed' := hseed n hn
    have heX : X (a n:ℝ).toNNReal ω=U n (0:ℝ).toNNReal ω := by simp [hU0,hseed'.1]
    have heD : D (a n:ℝ).toNNReal ω=V n (0:ℝ).toNNReal ω := by simp [hV0,hseed'.2]
    have hh := (hL' n hn).glue (by exact_mod_cast ha n) hT' htail heX heD
    exact hh.restrict hT (le_max_left _ _)
  have hAgree (n m : ℕ) (hn : N≤n) (hm : N≤m) (t : ℝ) (ht : 0≤t) :
      Xn n t ω=Xn m t ω ∧ Dn n t ω=Dn m t ω := by
    let u := min (a n:ℝ) (a m:ℝ)
    have hu : 0<u := lt_min (by exact_mod_cast ha n) (by exact_mod_cast ha m)
    by_cases ht' : t≤u
    · have htn := ht'.trans (min_le_left _ _)
      have htm := ht'.trans (min_le_right _ _)
      simp [Xn,Dn,htn,htm]
    · have hut : u≤t := le_of_not_ge ht'
      have hnu := (hCand n hn t ht).shift hu.le (sub_nonneg.mpr hut) (by linarith)
      have hmu := (hCand m hm t ht).shift hu.le (sub_nonneg.mpr hut) (by linarith)
      have hx : Xn n (u+0) ω=Xn m (u+0) ω := by simp [Xn,u,min_le_left,min_le_right]
      have hd : Dn n (u+0) ω=Dn m (u+0) ω := by simp [Dn,u,min_le_left,min_le_right]
      have hpos := (hCand n hn t ht).strictX u ⟨hu,hut⟩
      have hB' : Continuous (fun t=>w (u+t)-w u) :=
        (hw.comp (continuous_const.add continuous_id)).sub continuous_const
      let T : ℝ≥0 := ⟨t-u,sub_nonneg.mpr hut⟩
      have heq := IntermediateGapOn.unique hk hk4 hρ (T:=T) hB' hnu hmu hx hd (by simpa using hpos)
      have htT : t-u∈Icc (0:ℝ) (T:ℝ) := ⟨sub_nonneg.mpr hut,le_rfl⟩
      simpa [show u+(t-u)=t by ring] using And.intro (heq.1 htT) (heq.2 htT)
  have he (t : ℝ≥0) : X' t ω=Xn N t ω ∧ D' t ω=Dn N t ω := by
    have H : ∀ᶠ n : ℕ in atTop,Xn n t ω=Xn N t ω ∧ Dn n t ω=Dn N t ω :=
      eventually_atTop.2 ⟨N,fun n hn=>hAgree n N hn le_rfl t t.2⟩
    exact ⟨(tendsto_const_nhds.congr' (H.mono fun n h=>h.1.symm)).limsup_eq,
      (tendsto_const_nhds.congr' (H.mono fun n h=>h.2.symm)).limsup_eq⟩
  refine ⟨by rw [(he 0).1]; simp [Xn],by rw [(he 0).2]; simp [Dn],?_⟩
  intro T
  have hXeq : EqOn (fun t=>X' t.toNNReal ω) (Xn N · ω) (Icc (0:ℝ) T) := by
    intro t ht
    simpa only [Real.coe_toNNReal _ ht.1] using (he t.toNNReal).1
  have hDeq : EqOn (fun t=>D' t.toNNReal ω) (Dn N · ω) (Icc (0:ℝ) T) := by
    intro t ht
    simpa only [Real.coe_toNNReal _ ht.1] using (he t.toNNReal).2
  -- The record is invariant under changing values outside its finite horizon.
  exact (hCand N le_rfl T T.2).congr hXeq.symm hDeq.symm T.2

end IGBlueprint.Lib.N3_2
