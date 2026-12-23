import IGBlueprint.Lib.N13_2FinCls
import IGBlueprint.Lib.N13_1FinCts
import IGBlueprint.Lib.N13_1FinLvl

/-!
# Node 13.2: an embedding lifted to slit half-planes

`lift_slit`: an embedding `J` of the half-plane, with `J 0 = 0`, sends the half-plane slit by the stub `a`
into the half-plane slit by `J a`. In the charts of the two slit half-planes it is an embedding again,
continuous and injective up to the boundary, and real where the images of `J` are real or on the slit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb map_facts)
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {J : SphereMap} {a : Curve} {h h' : SphereMap} {r r' : Side → ℝ → ℝ}

theorem stub_map (hJ : Emb J) (h0 : J (pt 0) = pt 0) (ha : Stub a) :
    Stub (a.map J) ∧ (a.map J).trace = J '' a.trace ∧ (a.map J).finish = J a.finish := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := stub_image (Fine.of_emb hJ h0) ha
  exact ⟨⟨h1, h2.trans h0, h5.trans hJ.up.image_subset⟩, h4, h3⟩

/-- **An embedding between slit half-planes.** -/
theorem lift_slit (hJ : Emb J) (h0 : J (pt 0) = pt 0) (ha : Stub a) (hs : Slit a h r)
    (hs' : Slit (a.map J) h' r') : ∃ G : SphereMap, Emb G ∧ G (pt 0) = pt 0 ∧
      (∀ z ∈ closure half, h' (G z) = J (h z)) ∧
      ∀ y : ℝ, (h (realPt y) ∈ a.trace ∨ ∃ t, J (h (realPt y)) = realPt t) →
        ∃ t, G (realPt y) = realPt t := by
  obtain ⟨ha', htr, hfin⟩ := stub_map hJ h0 ha
  have fJ := Fine.of_emb hJ h0
  have fh := hs.fine ha
  have fh' := hs'.fine ha'
  set θ : SphereMap := J ∘ h with hθ
  have fθ : Fine θ := fJ.comp fh
  have ih : h '' half = half \ a.trace := hs.chart.1.1.2.2.1.image_eq
  have ih' : h' '' half = half \ J '' a.trace := by rw [← htr]; exact hs'.chart.1.1.2.2.1.image_eq
  have iθ : θ '' half = J '' half \ J '' a.trace := by
    rw [hθ, image_comp, ih, fJ.image_sdiff ha.trace_shut]
  have hsub : ∀ z ∈ half, θ z ∈ h' '' half := fun z hz => by
    have h1 : θ z ∈ θ '' half := ⟨z, hz, rfl⟩
    rw [iθ] at h1
    rw [ih']
    exact ⟨hJ.up.image_subset h1.1, h1.2⟩
  have fib' := slit_fib ha' hs'
  have fibθ : ∀ p, {x ∈ closure half | θ x = p}.Finite := by
    intro p
    by_cases hp : ∃ q ∈ closure half, J q = p
    · obtain ⟨q, hq, rfl⟩ := hp
      exact (slit_fib ha hs q).subset fun x hx => ⟨hx.1, hJ.inj (fh.maps hx.1) hq hx.2⟩
    · exact finite_empty.subset fun x hx => (hp ⟨h x, fh.maps hx.1, hx.2⟩).elim
  -- the extension
  set G₀ := trn h' θ with hG₀
  have spec : ∀ z ∈ half, G₀ z ∈ half ∧ h' (G₀ z) = θ z := fun z hz => trn_spec (hsub z hz)
  have hlim : ∀ w ∈ closure half, ∃ x, x ∈ closure half ∧ h' x = θ w ∧ Tendsto G₀ (𝓝[half] w) (𝓝 x) :=
    fun w hw => by
      obtain ⟨x, h1, h2, h3⟩ := trans_lim fh' fθ fib' hw (N := univ) univ_mem fun z hz => hsub z hz.1
      exact ⟨x, h1, h2, h3⟩
  set G : SphereMap := extendFrom half G₀ with hG
  have hnb : ∀ w ∈ closure half, (𝓝[half] w).NeBot := fun w hw => mem_closure_iff_nhdsWithin_neBot.1 hw
  have hGe : ∀ w ∈ closure half, G w ∈ closure half ∧ h' (G w) = θ w ∧ Tendsto G₀ (𝓝[half] w) (𝓝 (G w)) := by
    intro w hw
    obtain ⟨x, h1, h2, h3⟩ := hlim w hw
    have e : G w = x := extendFrom_eq hw h3
    rw [e]
    exact ⟨h1, h2, h3⟩
  have hGc : ContinuousOn G (closure half) := continuousOn_extendFrom Subset.rfl fun w hw => by
    obtain ⟨x, -, -, h3⟩ := hlim w hw
    exact ⟨x, h3⟩
  have hGh : ∀ z ∈ half, G z = G₀ z := fun z hz => by
    refine extendFrom_eq (subset_closure hz) ?_
    have h1 := trn_cont fh' fθ (N := univ) (fun z hz => hsub z hz.1)
    rw [inter_univ] at h1
    exact h1 z hz
  have hup : MapsTo G half half := fun z hz => by rw [hGh z hz]; exact (spec z hz).1
  -- the inner inverse
  have hinv : ∀ w ∈ closure half, h' w ∈ J '' half → ∃ x, ∀ q ∈ closure half, G q = w → q = x := by
    intro w hw hwJ
    have ho : IsOpen (J '' half) := fJ.cht.1.1.2.1.1
    have hN : h' ⁻¹' (J '' half) ∈ 𝓝[half] w :=
      ((fh'.cont w hw).mono subset_closure).preimage_mem_nhdsWithin (ho.mem_nhds hwJ)
    obtain ⟨x, h1, h2, h3⟩ := trans_lim fθ fh' fibθ hw hN fun z hz => by
      rw [iθ]
      refine ⟨hz.2, fun hm => ?_⟩
      have h4 : h' z ∈ h' '' half := ⟨z, hz.1, rfl⟩
      rw [ih'] at h4
      exact h4.2 hm
    refine ⟨x, fun q hq e => ?_⟩
    have := hnb q hq
    have h5 : Tendsto G₀ (𝓝[half] q) (𝓝[half] w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨e ▸ (hGe q hq).2.2, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz using (spec z hz).1
    have h6 : Tendsto (fun z => z) (𝓝[half] q) (𝓝 x) := by
      refine (h3.comp h5).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact trn_eq fθ.injh hz (spec z hz).2.symm
    exact tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) h6
  have hinn : ∀ q₁ ∈ closure half, ∀ q₂ ∈ closure half, G q₁ = G q₂ → h q₁ ∈ half → q₁ = q₂ := by
    intro q₁ h1 q₂ h2 e hp
    obtain ⟨x, hx⟩ := hinv (G q₁) (hGe q₁ h1).1 (by rw [(hGe q₁ h1).2.1]; exact ⟨_, hp, rfl⟩)
    rw [hx q₁ h1 rfl, hx q₂ h2 e.symm]
  have hpole : G pole = pole := by
    obtain ⟨h1, h2, -⟩ := hGe pole pole_mem
    refine hs'.pol _ h1 ?_
    rw [h2]
    show J (h pole) = pole
    rw [hs.chart.2.2, hJ.inf]
  have hzero : G (pt 0) = pt 0 := by
    obtain ⟨h1, h2, -⟩ := hGe (pt 0) pt_zero_mem
    refine hs'.tip _ h1 ?_
    rw [h2, hfin]
    show J (h (pt 0)) = _
    rw [hs.chart.2.1]
  have hnp : ∀ y : ℝ, G (realPt y) ≠ pole := fun y e => by
    have h1 := (hGe _ (realPt_mem y)).2.1
    rw [e, hs'.chart.2.2] at h1
    have h2 : h (realPt y) = pole := hJ.inj (fh.maps (realPt_mem y)) pole_mem (h1.symm.trans hJ.inf.symm)
    exact OnePoint.coe_ne_infty _ (hs.pol _ (realPt_mem y) h2)
  have hreal : ∀ y : ℝ, (h (realPt y) ∈ a.trace ∨ ∃ t, J (h (realPt y)) = realPt t) →
      ∃ t, G (realPt y) = realPt t := by
    intro y hy
    obtain ⟨h1, h2, -⟩ := hGe _ (realPt_mem y)
    rcases N7_3Fin.closed_cases h1 with h3 | h3 | ⟨t, h3⟩
    · exfalso
      have h4 : h' (G (realPt y)) ∈ h' '' half := ⟨_, h3, rfl⟩
      rw [h2, ih'] at h4
      rcases hy with hy | ⟨t, ht⟩
      · exact h4.2 ⟨_, hy, rfl⟩
      · have h5 := h4.1
        rw [show θ (realPt y) = realPt t from ht] at h5
        exact N7_3Fin.realPt_not_half t h5
    · exact absurd h3 (hnp y)
    · exact ⟨t, h3⟩
  -- the two places over the start of the slit
  have hroots : G (realPt (Side.left.sign * r .left 0)) ≠ G (realPt (Side.right.sign * r .right 0)) := by
    intro e
    set l := r .left 0 with hl
    set m := r .right 0 with hm
    have hl0 : 0 < l := hs.pos .left 0 le_rfl
    have hm0 : 0 < m := hs.pos .right 0 le_rfl
    simp only [Side.sign, neg_mul, one_mul] at e
    set T : ℝ → ℝ := fun y => (value (G (realPt y))).re with hT
    have hbank : ∀ y ∈ Icc (-l) m, h (realPt y) ∈ a.trace := by
      intro y hy
      rcases lt_trichotomy y 0 with h1 | h1 | h1
      · rcases hy.1.eq_or_lt with h2 | h2
        · have h3 := hs.val .left 0 le_rfl
          simp only [Side.sign, neg_mul, one_mul, neg_zero] at h3
          rw [← h2, h3, ha.trace_eq]
          exact .inl rfl
        · have h3 := hs.bank .left (-y) (by linarith) (by linarith)
          simp only [Side.sign, neg_mul, one_mul, neg_neg] at h3
          exact image_mono Ioo_subset_Icc_self h3
      · rw [h1, show realPt 0 = pt 0 from rfl, hs.chart.2.1]
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      · rcases hy.2.eq_or_lt with h2 | h2
        · have h3 := hs.val .right 0 le_rfl
          simp only [Side.sign, one_mul] at h3
          rw [h2, h3, ha.trace_eq]
          exact .inl rfl
        · have h3 := hs.bank .right y h1 h2
          simp only [Side.sign, one_mul] at h3
          exact image_mono Ioo_subset_Icc_self h3
    have hTv : ∀ y ∈ Icc (-l) m, G (realPt y) = realPt (T y) := by
      intro y hy
      obtain ⟨t, ht⟩ := hreal y (.inl (hbank y hy))
      rw [hT]; simp only
      rw [ht]; rfl
    have hTc : ContinuousOn T (Icc (-l) m) := by
      have h1 : Continuous fun y : ℝ => G (realPt y) := hGc.comp_continuous
        (OnePoint.continuous_coe.comp Complex.continuous_ofReal) realPt_mem
      intro y _
      exact (Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (f := fun y : ℝ => G (realPt y)) (N4_5.continuousAt_value (hnp y))
          h1.continuousAt)).continuousWithinAt
    have hT0 : T 0 = 0 := by
      show (value (G (pt 0))).re = 0
      rw [hzero]; rfl
    have heq : T (-l) = T m := by rw [hT]; simp only; rw [e]
    have hne : T m ≠ 0 := by
      intro h1
      have h2 := hTv m ⟨by linarith, le_rfl⟩
      rw [h1] at h2
      have h3 := (hGe _ (realPt_mem m)).2.1
      rw [h2, show realPt 0 = pt 0 from rfl, hs'.chart.2.1, hfin] at h3
      have h4 := hJ.inj (subset_closure ha.finish_mem) (fh.maps (realPt_mem m)) h3
      have h5 := hs.tip _ (realPt_mem m) h4.symm
      have h6 : realPt m = realPt 0 := h5
      exact hm0.ne' (N7_3Fin.realPt_inj h6)
    have ivt : ∀ {u v : ℝ}, u ≤ v → Icc u v ⊆ Icc (-l) m → ((T u = 0 ∧ T v = T m) ∨ (T u = T m ∧ T v = 0)) →
        ∃ y ∈ Icc u v, T y = T m / 2 := by
      intro u v huv hs1 hc
      have h1 := intermediate_value_uIcc (a := u) (b := v) (f := T) (by rw [uIcc_of_le huv]; exact hTc.mono hs1)
      rw [uIcc_of_le huv] at h1
      refine h1 ?_
      rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, mem_uIcc] <;>
        rcases le_total (T m) 0 with h2 | h2
      · right; constructor <;> linarith
      · left; constructor <;> linarith
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    obtain ⟨y₁, i1, j1⟩ := ivt (u := -l) (v := 0) (by linarith) (Icc_subset_Icc le_rfl hm0.le)
      (.inr ⟨heq, hT0⟩)
    obtain ⟨y₂, i2, j2⟩ := ivt (u := 0) (v := m) hm0.le (Icc_subset_Icc (by linarith) le_rfl)
      (.inl ⟨hT0, rfl⟩)
    have hh : T m / 2 ≠ 0 := div_ne_zero hne two_ne_zero
    have k1 : y₁ ≠ 0 := by rintro rfl; rw [hT0] at j1; exact hh j1.symm
    have k2 : y₂ ≠ 0 := by rintro rfl; rw [hT0] at j2; exact hh j2.symm
    have k3 : y₁ ≠ -l := by
      rintro rfl; rw [heq] at j1
      exact hne (by linarith)
    have h5 : h (realPt y₁) ∈ half := by
      have h3 := hs.bank .left (-y₁) (by have := lt_of_le_of_ne i1.2 k1; linarith)
        (by have := lt_of_le_of_ne i1.1 (Ne.symm k3); linarith)
      simp only [Side.sign, neg_mul, one_mul, neg_neg] at h3
      exact ha.sub (image_mono Ioo_subset_Ioc_self h3)
    have h6 : G (realPt y₁) = G (realPt y₂) := by
      rw [hTv y₁ ⟨i1.1, i1.2.trans hm0.le⟩, hTv y₂ ⟨by linarith [i2.1], i2.2⟩, j1, j2]
    have h7 := N7_3Fin.realPt_inj (hinn _ (realPt_mem _) _ (realPt_mem _) h6 h5)
    have := lt_of_le_of_ne i1.2 k1
    linarith [i2.1]
  -- injectivity
  have hinj : InjOn G (closure half) := by
    intro q₁ h1 q₂ h2 e
    have e1 : θ q₁ = θ q₂ := by rw [← (hGe q₁ h1).2.1, ← (hGe q₂ h2).2.1, e]
    have e2 : h q₁ = h q₂ := hJ.inj (fh.maps h1) (fh.maps h2) e1
    rcases shut_cases h1 with c1 | c1 | c1 | ⟨s₁, x₁, hx₁, c1⟩
    · exact (fh.sg q₂ h2 q₁ (c1 ▸ kor_pole) e2.symm).symm
    · exact (fh.sg q₂ h2 q₁ (kor_half c1) e2.symm).symm
    · exact (fh.sg q₂ h2 q₁ (c1 ▸ kor_zero) e2.symm).symm
    rcases shut_cases h2 with c2 | c2 | c2 | ⟨s₂, x₂, hx₂, c2⟩
    · exact fh.sg q₁ h1 q₂ (c2 ▸ kor_pole) e2
    · exact fh.sg q₁ h1 q₂ (kor_half c2) e2
    · exact fh.sg q₁ h1 q₂ (c2 ▸ kor_zero) e2
    by_cases hp : h q₁ ∈ half
    · exact hinn _ h1 _ h2 e hp
    · have key : ∀ (s : Side) (x : ℝ), 0 < x → h (realPt (s.sign * x)) ∉ half → ∃ m, 0 ≤ m ∧ x = r s m := by
        intro s x hx hn
        refine hs.all s x (le_of_not_gt fun hlt => hn ?_)
        exact ha.sub (image_mono Ioo_subset_Ioc_self (hs.bank s x hx hlt))
      obtain ⟨m₁, i1, j1⟩ := key s₁ x₁ hx₁ (c1 ▸ hp)
      obtain ⟨m₂, i2, j2⟩ := key s₂ x₂ hx₂ (c2 ▸ e2 ▸ hp)
      have e3 := e2
      rw [c1, c2, j1, j2, hs.val s₁ m₁ i1, hs.val s₂ m₂ i2] at e3
      have e4 := N7_3Fin.realPt_inj e3
      rcases i1.eq_or_lt with z1 | z1
      · have z2 : m₂ = 0 := by
          rw [← z1, mul_zero] at e4
          exact (mul_eq_zero.1 e4.symm).resolve_left (N13_1Fin.sign_ne _)
        rw [c1, c2, j1, j2, ← z1, z2] at e ⊢
        cases s₁ <;> cases s₂
        · rfl
        · exact absurd e hroots
        · exact absurd e.symm hroots
        · rfl
      · have hs12 : s₁ = s₂ := by
          cases s₁ <;> cases s₂ <;> simp only [Side.sign, neg_mul, one_mul] at e4
          · rfl
          · linarith
          · linarith
          · rfl
        subst hs12
        have := mul_left_cancel₀ (N13_1Fin.sign_ne s₁) e4
        rw [c1, c2, j1, j2, this]
  refine ⟨G, ⟨hGc, hinj, hpole, hup, ?_⟩, hzero, fun z hz => (hGe z hz).2.1, hreal⟩
  refine (trn_diff fh' fθ (D := H) Subset.rfl fun z hz => hsub _ ⟨z, hz, rfl⟩).congr fun z hz => ?_
  show value (G (pt z)) = value (G₀ (pt z))
  rw [hGh _ ⟨z, hz, rfl⟩]

end IGBlueprint.Lib.N13_2Fin
