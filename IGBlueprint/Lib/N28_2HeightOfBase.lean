import IGBlueprint.Lib.N28_2BaseSigned
import IGBlueprint.Lib.N27_3_SignedUnique
import IGBlueprint.Lib.N27_3_Transport

/-! Node 28.2, `height_of_base`: the height of the helper packet at the base of the loop is one
turn of the marked field, with the sign of the side of the packet. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2
open IGBlueprint.Lib.N27_5 (Lab Draw diskLaw0)

theorem argOf_near {A : Passage} {u : ℝ} (hA : A.localArc u) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (u, u), q.1 < q.2 → ArgOf (A.arg q.1 q.2) (A.pos q.2 - A.pos q.1) := by
  obtain ⟨d, hd, -, -, -, hl⟩ := hA
  have h1 : Icc (u - d) (u + d) ∈ 𝓝 u := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [prod_mem_nhds h1 h1] with q hq hlt
  exact hl.2 q ⟨hq.1, hq.2, hlt⟩

/-- Along a ride two readings differ by whole turns, in units of the offsets. -/
theorem ride_turns {k : ℝ} (hk : flowing k) {A a : Passage} {r s x : ℝ} {f : ℝ → ℝ}
    (ra : Rides A a k r s f) (hx : x ∈ Icc r s) (hA : A.localArc x) (ha : a.localArc (f x)) :
    ∃ i : ℤ, a.offset - A.offset = chi k * (fullTurn * i) ∧
      ∀ᶠ y : ℝ × ℝ in 𝓝 (x, x), y.1 ∈ Icc r s → y.2 ∈ Icc r s → y.1 < y.2 →
        A.arg y.1 y.2 = a.arg (f y.1) (f y.2) + fullTurn * i := by
  have hchi : chi k ≠ 0 := (N27_3.chi_pos' hk).ne'
  obtain ⟨hrs, -, hm, hc, hp, harg⟩ := ra
  have hfx : ContinuousWithinAt f (Icc r s) x := hc x hx
  have h1 : Tendsto (fun y : ℝ × ℝ => (f y.1, f y.2)) (𝓝[Icc r s ×ˢ Icc r s] (x, x))
      (𝓝 (f x, f x)) := by
    rw [nhdsWithin_prod_eq, nhds_prod_eq]
    exact Tendsto.prodMap hfx hfx
  have h2 := eventually_nhdsWithin_iff.1 (h1.eventually (argOf_near ha))
  have key : ∀ᶠ y : ℝ × ℝ in 𝓝 (x, x), y.1 ∈ Icc r s → y.2 ∈ Icc r s → y.1 < y.2 →
      a.offset - A.offset = chi k * (A.arg y.1 y.2 - a.arg (f y.1) (f y.2)) ∧
      ∃ i : ℤ, A.arg y.1 y.2 - a.arg (f y.1) (f y.2) = i * fullTurn := by
    filter_upwards [harg x hx, argOf_near hA, h2] with y h3 h4 h5 hy1 hy2 hlt
    have h6 := h5 ⟨hy1, hy2⟩ (hm hy1 hy2 hlt)
    rw [(hp _ hy1).2.2, (hp _ hy2).2.2] at h6
    exact ⟨by linear_combination -(h3 hy1 hy2 hlt), N27_3.argOf_sub (h4 hlt) h6⟩
  -- one admissible pair near the point
  obtain ⟨y, hy, hy1, hy2, hlt⟩ : ∃ y : ℝ × ℝ, (y.1 ∈ Icc r s → y.2 ∈ Icc r s → y.1 < y.2 →
      a.offset - A.offset = chi k * (A.arg y.1 y.2 - a.arg (f y.1) (f y.2)) ∧
      ∃ i : ℤ, A.arg y.1 y.2 - a.arg (f y.1) (f y.2) = i * fullTurn) ∧
      y.1 ∈ Icc r s ∧ y.2 ∈ Icc r s ∧ y.1 < y.2 := by
    rcases hx.2.lt_or_eq with h3 | h3
    · have h4 : Tendsto (fun z : ℝ => (x, z)) (𝓝[>] x) (𝓝 (x, x)) :=
        ((by fun_prop : Continuous fun z : ℝ => (x, z)).continuousAt).mono_left nhdsWithin_le_nhds
      obtain ⟨z, hz, hz'⟩ := ((h4.eventually key).and (Ioo_mem_nhdsGT h3)).exists
      exact ⟨(x, z), hz, hx, ⟨hx.1.trans hz'.1.le, hz'.2.le⟩, hz'.1⟩
    · have h4 : Tendsto (fun z : ℝ => (z, x)) (𝓝[<] x) (𝓝 (x, x)) :=
        ((by fun_prop : Continuous fun z : ℝ => (z, x)).continuousAt).mono_left nhdsWithin_le_nhds
      obtain ⟨z, hz, hz'⟩ := ((h4.eventually key).and
        (Ioo_mem_nhdsLT (show r < x by rw [h3]; exact hrs))).exists
      exact ⟨(z, x), hz, ⟨hz'.1.le, hz'.2.le.trans hx.2⟩, hx, hz'.2⟩
  obtain ⟨h3, i, hi⟩ := hy hy1 hy2 hlt
  have h4 : a.offset - A.offset = chi k * (fullTurn * i) := by rw [h3, hi]; ring
  refine ⟨i, h4, ?_⟩
  filter_upwards [key] with z hz h5 h6 h7
  have h8 := (hz h5 h6 h7).1
  rw [h4] at h8
  linear_combination -(mul_left_cancel₀ hchi h8)

/-- A signed meeting of two rays is a signed meeting of two passages which ride on them. At the
second passage the ride is used on the left only. -/
theorem signed_ride {k : ℝ} (hk : flowing k) {A B a b : Passage} {r s r' s' u t : ℝ}
    {f j : ℝ → ℝ} (ra : Rides A a k r s f) (rb : Rides B b k r' s' j) (hu : u ∈ Ioo r s)
    (ht : t ∈ Ioc r' s') (hA : A.localArc u) (hB : B.localArc t) {e : Side} {d : ℝ}
    (h : a.signed b k (f u) (j t) e d) : A.signed B k u t e d := by
  obtain ⟨⟨hla, hlb, hpos⟩, F, ⟨hF, hF0, N, hN, hNm, hNi⟩, hfrom, m, n, ⟨hma, hnb⟩, hd⟩ := h
  have hu' : u ∈ Icc r s := Ioo_subset_Icc_self hu
  have ht' : t ∈ Icc r' s' := Ioc_subset_Icc_self ht
  obtain ⟨iA, hiA, hargA⟩ := ride_turns hk ra hu' hA hla
  obtain ⟨iB, hiB, hargB⟩ := ride_turns hk rb ht' hB hlb
  obtain ⟨-, -, hfm, hfc, hfp, -⟩ := ra
  obtain ⟨-, -, hjm, hjc, hjp, -⟩ := rb
  have hIu : Icc r s ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
  have hIt : Icc r' s' ∈ 𝓝[<] t :=
    mem_of_superset (Ioo_mem_nhdsLT ht.1) fun v hv => ⟨hv.1.le, hv.2.le.trans ht.2⟩
  have hfu : ContinuousAt f u := hfc.continuousAt hIu
  have hfr : Tendsto f (𝓝[>] u) (𝓝[>] (f u)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hfu.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIu] with v hv hv'
    exact hfm hu' hv' hv
  have hjl : Tendsto j (𝓝[<] t) (𝓝[<] (j t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (hjc t ht').tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hIt))
    · filter_upwards [self_mem_nhdsWithin, hIt] with v hv hv'
      exact hjm hv' ht' hv
  have hjo : 𝓝[<] (j t) ≤ Filter.map j (𝓝[<] t) := by
    intro S hS
    obtain ⟨l, hl, hlS⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht.1).1 (mem_map.1 hS)
    have hlt : max l r' < t := max_lt hl ht.1
    have hsub : Icc (max l r') t ⊆ Icc r' s' := Icc_subset_Icc (le_max_right _ _) ht.2
    have h1 := intermediate_value_Ioo hlt.le (hjc.mono hsub)
    refine mem_of_superset (Ioo_mem_nhdsLT
      (hjm (hsub ⟨le_rfl, hlt.le⟩) ht' hlt)) fun y hy => ?_
    obtain ⟨v, hv, rfl⟩ := h1 hy
    exact hlS ⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩
  have hheight : ∀ v ∈ Icc r' s', F.height e B v = F.height e b (j v) := by
    intro v hv
    unfold Flattening.height
    rw [(hjp v hv).2.2]
  refine ⟨⟨hA, hB, by rw [← (hfp u hu').2.2, hpos, (hjp t ht').2.2]⟩, F,
    ⟨hF, by rw [← (hfp u hu').2.2, hF0], f ⁻¹' N ∩ Icc r s,
      inter_mem (hfu.preimage_mem_nhds hN) hIu, ?_, ?_⟩, ⟨?_, ?_⟩, m + iA, n + iB, ⟨?_, ?_⟩, ?_⟩
  · intro v hv w hw hvw
    show (F.F (A.pos v)).re < (F.F (A.pos w)).re
    rw [← (hfp v hv.2).2.2, ← (hfp w hw.2).2.2]
    exact hNm hv.1 hw.1 (hfm hv.2 hw.2 hvw)
  · intro v hv
    rw [← (hfp v hv.2).2.2]
    exact hNi _ hv.1
  · filter_upwards [hjl.eventually hfrom.1, hIt] with v hv hv'
    rwa [hheight v hv']
  · have h1 : ∃ᶠ v in 𝓝[<] t, 0 < F.height e b (j v) := frequently_map.1 (hfrom.2.filter_mono hjo)
    refine (h1.and_eventually hIt).mono fun v hv => ?_
    rw [hheight v hv.2]
    exact hv.1
  · have h1 : Tendsto (fun v : ℝ => (u, v)) (𝓝[>] u) (𝓝 (u, u)) :=
      ((by fun_prop : Continuous fun v : ℝ => (u, v)).continuousAt).mono_left nhdsWithin_le_nhds
    filter_upwards [hfr.eventually hma, h1.eventually hargA, self_mem_nhdsWithin,
      nhdsWithin_le_nhds hIu] with v h2 h3 h4 h5
    have h6 := h3 hu' h5 h4
    unfold Flattening.angle at h2 ⊢
    rw [(hfp u hu').2.2, (hfp v h5).2.2] at h2
    push_cast
    linear_combination h2 + h6
  · have h1 : Tendsto (fun v : ℝ => (v, t)) (𝓝[<] t) (𝓝 (t, t)) :=
      ((by fun_prop : Continuous fun v : ℝ => (v, t)).continuousAt).mono_left nhdsWithin_le_nhds
    filter_upwards [hjl.eventually hnb, h1.eventually hargB, self_mem_nhdsWithin, hIt]
      with v h2 h3 h4 h5
    have h6 := h3 h5 ht' h4
    unfold Flattening.angle at h2 ⊢
    rw [(hjp t ht').2.2, (hjp v h5).2.2] at h2
    push_cast
    linear_combination h2 + h6
  · have hper : period k = fullTurn * chi k := rfl
    rw [hd, hper]
    push_cast
    linear_combination hiB - hiA

variable {p : Seed} (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) {F : Frame}
  (hv : F.valid p) {τ : PlaneRay → ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ)

include hp hk hv in
/-- The height of the packet is one turn of the marked field, with the sign of its side. -/
theorem height_of_base_at : ∀ᵐ x ∂entrance p, ∀ y, F.Regular p y → ∀ t,
    ∀ (K : ContactData F p x y t) (f : Fld F.V) (P : HelperPacket K f),
      P.e.sign * P.g.height p.q = p.r := by
  have hsrc : ∀ᵐ a ∂p.rayLaw, N29_1.LogProps a ∧ Continuous a.tipLog :=
    (N29_1.ae_logProps hp hk).and (N29_1.ae_continuous_tipLog hp hk)
  have hent : ∀ᵐ q ∂entrance p, N29_1.LogProps q.1 ∧ Continuous q.1.tipLog :=
    ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a ∧ Continuous a.tipLog)
      measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact hsrc)
  filter_upwards [plane_reg hp hk, hent] with x hx hlog y hreg t K f P
  have hfl : flowing p.q := ⟨hp.1, hk⟩
  have hinj : InjOn P.C.map (points P.C.cap) := P.good.2.2.2.1
  have ht : t ∈ Ioc K.b K.s := ⟨K.hb.2, K.hs.1⟩
  have hu : K.u ∈ Ioo K.a K.d := ⟨K.ha.2, K.hud⟩
  obtain ⟨δ, La, -⟩ := N27_3.link_of_follows hinj P.fol₀ ⟨P.hl, P.hT.trans P.hTr⟩
  obtain ⟨ε, Lb, -⟩ := N27_3.link_of_follows hinj P.fol₁ ⟨P.hm, K.f₁_le.trans_lt P.hn⟩
  have hA := hx.strand K.i (F.m 0)
  have hB := hx.strand K.i (F.m 1)
  have hpos : K.b₀.pos (K.f₀ K.u) = K.b₁.pos (K.f₁ t) := by
    rw [(K.ride₀.2.2.2.2.1 _ K.u_mem').2.2, (K.ride₁.2.2.2.2.1 _ K.t_mem').2.2, hA.2.1, hB.2.1]
    exact K.before.2.1.2.1
  have h1 := N27_3.common_signed hfl P.good La Lb (hreg K.i₀).1 (hreg K.i₁).1 hpos P.ori.2.2.2.2
  have h2 := signed_ride hfl K.ride₀ K.ride₁ hu ht (hA.2.2 _) (hB.2.2 _) h1
  obtain ⟨e, h3⟩ := Corner.base_of_contact hx hlog.1 hlog.2 hv.2.2.2.1 K
  obtain ⟨he, hd⟩ := N27_3.signed_unique h2 h3
  have hs : e.sign * e.sign = 1 := by cases e <;> norm_num [Side.sign]
  rw [he, hd, ← mul_assoc, hs, one_mul]

include hp hk hv in
omit hτ in
theorem height_of_base : ∀ᵐ x ∂entrance p, ∀ y, F.Regular p y →
    ∀ (K : ContactData F p x y (τ x.1)) (f : Fld F.V) (P : HelperPacket K f),
      P.e.sign * P.g.height p.q = p.r :=
  (height_of_base_at hp hk hv).mono fun x h y hy K f P => h y hy _ K f P

end IGBlueprint.Lib.N28_2
