import IGBlueprint.Lib.N47_3FinPcz
import IGBlueprint.Lib.N47_3FinJnc
import IGBlueprint.Lib.N43_3FinWord

/-!
# Node 47.3, `JoinStep`

**`joinStep : JoinStep`**: the paths of a program from the late tips follow the ray of the target from an arbitrarily small beginning up to a fixed
time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib.N43_4Fin
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen outerSteps_valid placeStep)
open IGBlueprint.Lib.N61_4Fin (cont_out inj_out)

local notation "𝕀" => unitInterval

/-- A stretch of a beginning, with its times inside. -/
theorem pre_strict {A B : Curve} (hB : B.Simple) (h : A.Prefix B) (hA : A.start ≠ A.finish) {s s' : ℝ} (hs : 0 < s) (hss : s < s') (hs' : s' < 1) :
    ∃ r r', 0 < r ∧ r < r' ∧ r' < 1 ∧ B.run '' Icc 0 r = A.run '' Icc 0 s ∧ B.part r r' = A.part s s' := by
  obtain ⟨τ, hτ, rfl⟩ := h
  have hτ0 : 0 < τ := hτ.1.lt_of_ne fun h => hA (by rw [run_part_zero, run_part_one, ← h])
  have hAs : (B.part 0 τ).Simple := N4_5B.simple_part hB le_rfl hτ0 hτ.2
  obtain ⟨χ, hχ⟩ := N61_4Fin.part_clock B le_rfl hτ.1 hτ.2
  have hmem : ∀ x ∈ 𝕀, 0 + (τ - 0) * x ∈ 𝕀 := fun x hx => by
    simp only [zero_add, sub_zero]; exact ⟨mul_nonneg hτ.1 hx.1, (mul_le_of_le_one_right hτ.1 hx.2).trans hτ.2⟩
  have hst : StrictMonoOn χ 𝕀 := hχ.strict fun x hx y hy e => by
    have h1 := hB (hmem x hx) (hmem y hy) e
    simp only [zero_add, sub_zero] at h1
    exact mul_left_cancel₀ hτ0.ne' h1
  obtain ⟨x, hx, ex⟩ := hχ.surj (y := s) ⟨hs.le, (hss.trans hs').le⟩
  obtain ⟨y, hy, ey⟩ := hχ.surj (y := s') ⟨(hs.trans hss).le, hs'.le⟩
  have hxy : x < y := (hst.lt_iff_lt hx hy).1 (by rw [ex, ey]; exact hss)
  have hx0 : 0 < x := hx.1.lt_of_ne fun h => hs.ne (by rw [← ex, ← h, hχ.zero])
  have hy1 : y < 1 := hy.2.lt_of_ne fun h => hs'.ne (by rw [← ey, h, hχ.one])
  have key : ∀ {a b : ℝ}, (fun u => B.run (0 + (τ - 0) * u)) '' Icc a b = B.run '' Icc (τ * a) (τ * b) := fun {a b} => by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨τ * u, ⟨mul_le_mul_of_nonneg_left hu.1 hτ.1, mul_le_mul_of_nonneg_left hu.2 hτ.1⟩, by simp only [zero_add, sub_zero]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v / τ, ⟨(le_div_iff₀' hτ0).2 hv.1, (div_le_iff₀' hτ0).2 hv.2⟩, by simp only [zero_add, sub_zero, mul_div_cancel₀ v hτ0.ne']⟩
  refine ⟨τ * x, τ * y, mul_pos hτ0 hx0, mul_lt_mul_of_pos_left hxy hτ0, (mul_lt_of_lt_one_right hτ0 hy1).trans_le hτ.2, ?_, ?_⟩
  · have h1 := hχ.image le_rfl hx.1 hx.2
    rw [hχ.zero, ex, key, mul_zero] at h1
    exact h1.symm
  · have h1 := hχ.image hx.1 hxy.le hy.2
    rw [ex, ey, key] at h1
    have h2 := hχ.run x hx
    rw [ex] at h2
    have h3 : Same B (τ * x) (τ * y) (B.part 0 τ) s s' := ⟨by rw [h2]; simp only [zero_add, sub_zero], h1.symm⟩
    exact h3.part_eq hB hAs (mul_nonneg hτ.1 hx.1) (mul_le_mul_of_nonneg_left hxy.le hτ.1) ((mul_le_of_le_one_right hτ.1 hy.2).trans hτ.2) hs.le hss.le hs'.le

variable {k θ : ℝ} {b : Steps} {o u : ℂ} {h : HField}

theorem Rayed.sub {y : ℂ} (hR : Rayed k θ b h y) : (halfPath k θ b y h).trace ⊆ closure half := by
  have h1 : closure (Ico (0 : ℝ) 1) = Icc 0 1 := closure_Ico zero_ne_one
  rintro _ ⟨t, ht, rfl⟩
  exact map_mem_closure (N43_4Fin.cont _) (h1.symm ▸ ht) hR.open_sub

/-- The round chart maps open sets of the half-plane to open sets. -/
theorem open_out (hu : u ∈ H) {U : Set Sph} (hU : IsOpen U) (hUh : U ⊆ half) : IsOpen (roundOut u '' U) := by
  have hc := cont_out hu
  have hi := inj_out hu
  have h1 : roundOut u '' U = disc \ roundOut u '' (closure half \ U) := by
    have hb : BijOn (roundOut u) half disc := (N47_2Fin.bijOn_roundIn hu).comp
      ⟨N17_2Raw.mapsTo_exchange_half, N7_1C.exchange_injective.injOn, fun y hy => ⟨exchange y, N17_2Raw.mapsTo_exchange_half hy, N3_2.exchange_exchange y⟩⟩
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hb.mapsTo (hUh hx), ?_⟩
      rintro ⟨y, hy, e⟩
      exact hy.2 (hi hy.1 (subset_closure (hUh hx)) e ▸ hx)
    · rintro ⟨hp, hn⟩
      obtain ⟨x, hx, rfl⟩ := hb.surjOn hp
      exact ⟨x, by_contra fun h => hn ⟨x, ⟨subset_closure hx, h⟩, rfl⟩, rfl⟩
  rw [h1]
  exact disc_open.sdiff ((isClosed_closure.sdiff hU).isCompact.image_of_continuousOn (hc.mono sdiff_subset)).isClosed

theorem out_centre (hu : u ∈ H) : roundOut u (pt (-u⁻¹)) = pt 0 := by
  have h0 : u ≠ 0 := fun h => by rw [h] at hu; exact lt_irrefl (0 : ℝ) hu
  show roundIn u (exchange (pt (-u⁻¹))) = _
  rw [N59_2Fin.exchange_of_ne (neg_ne_zero.2 (inv_ne_zero h0)), inv_neg, inv_inv, neg_neg, N47_2Fin.roundIn_self hu]

theorem neg_inv_H (hu : u ∈ H) : -u⁻¹ ∈ H := by
  have h0 : u ≠ 0 := fun h => by rw [h] at hu; exact lt_irrefl (0 : ℝ) hu
  obtain ⟨x, hx, e⟩ := N17_2Raw.mapsTo_exchange_half (show pt u ∈ half from ⟨u, hu, rfl⟩)
  rw [N59_2Fin.exchange_of_ne h0] at e
  exact OnePoint.coe_injective e ▸ hx

/-- **The tails in the disc.** -/
theorem tail_disc (hu : u ∈ H) {z : ℕ → ℂ} (hX : Rayed k θ b h (-u⁻¹)) (hZ : ∀ i, Rayed k θ b h (z i))
    (hT : ∀ V ∈ 𝓝 (-u⁻¹), ∃ N ∈ 𝓝 (-u⁻¹), N ⊆ V ∧ ∀ i, ∀ r ∈ Ico (0 : ℝ) 1, (halfPath k θ b (z i) h).run r ∈ pt '' N →
      ∃ t ∈ Icc r 1, ∃ s ∈ 𝕀, Joins (halfPath k θ b (-u⁻¹) h) s (halfPath k θ b (z i) h) t ∧
        (halfPath k θ b (z i) h).run '' Icc r t ⊆ pt '' V ∧ (halfPath k θ b (-u⁻¹) h).run '' Icc 0 s ⊆ pt '' V)
    {V' : Set Sph} (hV : V' ∈ 𝓝 (pt 0)) : ∃ N, IsOpen N ∧ pt 0 ∈ N ∧ N ⊆ V' ∧ ∀ i, ∀ r ∈ Ico (0 : ℝ) 1,
      ((halfPath k θ b (z i) h).map (roundOut u)).run r ∈ N → ∃ t ∈ Icc r 1, ∃ s ∈ 𝕀,
        Joins ((halfPath k θ b (-u⁻¹) h).map (roundOut u)) s ((halfPath k θ b (z i) h).map (roundOut u)) t ∧
        ((halfPath k θ b (z i) h).map (roundOut u)).run '' Icc r t ⊆ V' ∧ ((halfPath k θ b (-u⁻¹) h).map (roundOut u)).run '' Icc 0 s ⊆ V' := by
  have ho : -u⁻¹ ∈ H := neg_inv_H hu
  have hc := cont_out hu
  have hi := inj_out hu
  have h1 : pt ⁻¹' (roundOut u ⁻¹' V') ∈ 𝓝 (-u⁻¹) := by
    have h2 : ContinuousAt (roundOut u) (pt (-u⁻¹)) := (hc.mono subset_closure).continuousAt (N17_2Far.isOpen_half.mem_nhds ⟨_, ho, rfl⟩)
    exact (h2.comp OnePoint.continuous_coe.continuousAt).preimage_mem_nhds (by
      show V' ∈ 𝓝 (roundOut u (pt (-u⁻¹))); rwa [out_centre hu])
  obtain ⟨N, hN, hNV, hTN⟩ := hT _ h1
  have hopen : IsOpen (interior N ∩ H) := isOpen_interior.inter hWin.isOpen
  refine ⟨roundOut u '' (pt '' (interior N ∩ H)), open_out hu (OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen) (image_mono inter_subset_right),
    ⟨_, ⟨_, ⟨mem_interior_iff_mem_nhds.2 hN, ho⟩, rfl⟩, out_centre hu⟩, ?_, fun i r hr hrN => ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hNV (interior_subset hx.1)
  obtain ⟨σ, hσ⟩ := exists_seen (hc.mono (hZ i).sub) (hi.mono (hZ i).sub)
  obtain ⟨ρ, hρ⟩ := exists_seen (hc.mono hX.sub) (hi.mono hX.sub)
  obtain ⟨r₁, hr₁, rfl⟩ := hσ.surj (y := r) ⟨hr.1, hr.2.le⟩
  have hr₁1 : r₁ < 1 := hr₁.2.lt_of_ne fun h => hr.2.ne (by rw [h, hσ.one])
  rw [hσ.run r₁ hr₁] at hrN
  obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hrN
  have e1 := hi (subset_closure ⟨x, hx.2, rfl⟩) ((hZ i).sub ⟨r₁, hr₁, rfl⟩) e
  obtain ⟨t, ht, s, hs, j1, j2, j3⟩ := hTN i r₁ ⟨hr₁.1, hr₁1⟩ (e1 ▸ ⟨x, interior_subset hx.1, rfl⟩)
  have ht1 : t ∈ 𝕀 := ⟨hr₁.1.trans ht.1, ht.2⟩
  refine ⟨σ t, ⟨hσ.mono.monotoneOn hr₁ ht1 ht.1, (hσ.mem ht1).2⟩, ρ s, hρ.mem hs, joins_map hρ hσ hs ht1 j1, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y₁, hy₁, rfl⟩ := hσ.surj (y := y) ⟨(hσ.mem hr₁).1.trans hy.1, hy.2.trans (hσ.mem ht1).2⟩
    rw [hσ.run y₁ hy₁]
    obtain ⟨x', hx', e'⟩ := j2 ⟨y₁, ⟨(hσ.mono.le_iff_le hr₁ hy₁).1 hy.1, (hσ.mono.le_iff_le hy₁ ht1).1 hy.2⟩, rfl⟩
    rw [← e']; exact hx'
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y₁, hy₁, rfl⟩ := hρ.surj (y := y) ⟨hy.1, hy.2.trans (hρ.mem hs).2⟩
    rw [hρ.run y₁ hy₁]
    obtain ⟨x', hx', e'⟩ := j3 ⟨y₁, ⟨hy₁.1, (hρ.mono.le_iff_le hy₁ hs).1 hy.2⟩, rfl⟩
    rw [← e']; exact hx'

variable {D : HitBook} {p : HitProgram} {K : ℝ} {w : Word} {d : Candidate} {g : HField}

/-- **One late candidate.** -/
theorem join_cand (hF : Fine K w u p D d g) (hc : Case D K w u p) (hd : d.valid K w) (hret : retains p D K w u g d) {ι : Type} {O : Curve} {R : ι → Curve}
    {N V' : Set Sph} {a : ℝ} (hO : O.Simple) (hR : ∀ i, (R i).Simple) (hO0 : O.run 0 = pt 0) (hN : IsOpen N) (hNV : N ⊆ V') (hV : IsClosed V')
    (hVG : V' ⊆ disc \ p.aim D 0) (hOG : O.run '' Icc 0 a ⊆ disc \ p.aim D 0) (ha : a ∈ Ioo (0 : ℝ) 1) (haV : O.run a ∉ V')
    (tail : ∀ i, ∀ r ∈ Ico (0 : ℝ) 1, (R i).run r ∈ N → ∃ t ∈ Icc r 1, ∃ s ∈ 𝕀, Joins O s (R i) t ∧ (R i).run '' Icc r t ⊆ V' ∧ O.run '' Icc 0 s ⊆ V')
    (pc : ∀ T : ℚ, 0 < rt T → ((rt T : NNReal) : ENNReal) ≤ N42_1Fin.ftime (Outward.initial (dual K)
      ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h) (dual K) (shiftT (d.slit K w g).log (turn0 p D d u)) →
      Act (dual K) (PV p D d u) (turn0 p D d u) (rt T) (runL (dual K) (PV p D d u) (d.slit K w g) 0) →
      ∀ x y : ℝ, 0 < x → x < y → y < 1 →
        (((fst0 p D K w d u g (rt T)).map (d.place u ∘ (d.slit K w g).state.chart)).part x y).trace ⊆ disc →
        ∃ i r t, 0 ≤ r ∧ r ≤ t ∧ t ≤ 1 ∧ Same (R i) r t ((fst0 p D K w d u g (rt T)).map (d.place u ∘ (d.slit K w g).state.chart)) x y)
    (hτ : d.tip K w u g ∈ N) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ s' ∈ Ioo s 1, ∃ t ∈ Ioo 0 a, ((p.path D K w u g d).part 0 s).trace ∪ (O.part 0 t).trace ⊆ V' ∧
      (p.path D K w u g d).part s s' = O.part t a := by
  obtain ⟨T, hT0, hTf, hA, hY⟩ := hF.exit hc hd (C := V' ∪ O.run '' Icc 0 a) (hV.union (isCompact_Icc.image (N43_4Fin.cont O)).isClosed)
    (union_subset hVG hOG) (Or.inl (hNV hτ))
  have pc' := pc T hT0 hTf hA
  set Y := (fst0 p D K w d u g (rt T)).map (d.place u ∘ (d.slit K w g).state.chart)
  obtain ⟨y1, y2, y3, y4⟩ := hY
  have hne : Y.start ≠ Y.finish := fun e => y4 (Or.inl (e ▸ y3 ▸ hNV hτ))
  have hYZ := N49_3Fin.trace_prefix y1
  have hZ : (p.path D K w u g d).Simple := hret.2.1
    ⟨_, hYZ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, _, hYZ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hne⟩
  have hYs : Y.Simple := by
    obtain ⟨τ, hτ, e⟩ := y1
    rw [← e] at hne ⊢
    refine N4_5B.simple_part hZ le_rfl (hτ.1.lt_of_ne fun h => hne (by rw [run_part_zero, run_part_one, ← h])) hτ.2
  obtain ⟨s, hs, s', hs', t, ht, h1, h2, h3⟩ := join_core hYs hO hR tail
    (fun x y hx hxy hy => pc' x y hx hxy hy ((N6_4Fin.trace_part_sub hx.le hxy.le hy.le).trans (y2.trans sdiff_subset)))
    hN (by show Y.start ∈ N; rw [y3]; exact hτ) (fun h => y4 (Or.inl h)) (fun h => y4 (Or.inr h)) hV ha haV hNV
    (fun h => hret.2.2.1 (hO0 ▸ hYZ h))
  obtain ⟨r, r', r1, r2, r3, r4, r5⟩ := pre_strict hZ y1 hne hs.1 hs'.1 hs'.2
  refine ⟨r, ⟨r1, r2.trans r3⟩, r', ⟨r2, r3⟩, t, ht, union_subset ?_ ?_, r5.trans h3⟩
  · rw [trace_part _ le_rfl r1.le (r2.trans r3).le, r4]; exact h1
  · rw [trace_part _ le_rfl ht.1.le (ht.2.trans ha.2).le]; exact h2

/-- **JoinStep.** -/
theorem joinStep : JoinStep := by
  intro D K w u p B hc hB hBv
  have hK : 4 < K := by linarith [hc.hK]
  obtain ⟨hk, hk2⟩ := N43_3Fin.dual_flowing hc.hK
  have ho := neg_inv_H hc.hu
  have hbv := outerSteps_valid K w
  obtain ⟨z, hz, -⟩ := exists_list 0
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 ⟨i, rfl⟩
  obtain ⟨o1, o2⟩ := N47_2Fin.Pie.out_law K w
  have e1 := tail_half hk.1 hk2 hbv (p.first - π) hzH ho
  have e2 := ae_rayed (θ := p.first - π) hk.1 hk2 hbv ho
  have e3 := ae_all_iff.2 fun i => ae_rayed (θ := p.first - π) hk.1 hk2 hbv (hzH i)
  have e4 := ae_all_iff.2 fun i => N43_4Fin.ae_rep (θ := p.first - π) hk (by linarith) hbv (hzH i)
  rw [← o2] at e1 e2 e3 e4
  filter_upwards [ae_of_ae_map o1 e1, ae_of_ae_map o1 e2, ae_of_ae_map o1 e3, ae_of_ae_map o1 e4, (ae_ball_iff hB).2 fun d hd => ae_fine hc (hBv d hd),
    (ae_ball_iff hB).2 fun d hd => ae_pieces0 hc (hBv d hd) hz, (ae_ball_iff hB).2 fun d hd => retainStep D K w u p d hc (hBv d hd)]
    with g g1 g2 g3 g4 g5 g6 g7
  have hcont := cont_out hc.hu
  have hinj := inj_out hc.hu
  obtain ⟨σ, hσ⟩ := exists_seen (hcont.mono g2.sub) (hinj.mono g2.sub)
  have hO : (origin p K w u g).Simple := hσ.simple.2 g2.simple
  have hO0 : (origin p K w u g).run 0 = pt 0 := by
    refine hσ.start.trans ?_
    rw [show (halfPath (dual K) (p.first - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)).start = pt (-u⁻¹) from g2.start]
    exact out_centre hc.hu
  have hG : IsOpen (disc \ p.aim D 0) := disc_open.sdiff (aim_closed p D 0)
  have h0G : pt 0 ∈ disc \ p.aim D 0 := by
    refine ⟨⟨0, by simp [IGBlueprint.D], rfl⟩, fun h => ?_⟩
    unfold HitProgram.aim at h
    cases ht : p.tests with
    | nil => rw [ht] at h; exact h
    | cons i l => rw [ht] at h; exact hc.hp.1 i l ht h
  obtain ⟨a, ha, haG⟩ : ∃ a ∈ Ioo (0 : ℝ) 1, (origin p K w u g).run '' Icc 0 a ⊆ disc \ p.aim D 0 := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 ((N43_4Fin.cont (origin p K w u g)).continuousAt.preimage_mem_nhds (x := 0)
      (hG.mem_nhds (by rw [hO0]; exact h0G)))
    refine ⟨min (ε / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2.trans (min_le_left _ _)])
  refine ⟨a, ha, fun V hV => ?_⟩
  have haO : (origin p K w u g).run a ≠ pt 0 := fun h =>
    ha.1.ne' (hO ⟨ha.1.le, ha.2.le⟩ ⟨le_rfl, zero_le_one⟩ (h.trans hO0.symm))
  obtain ⟨V', hV'1, hV'2, hV'3⟩ := exists_mem_nhds_isClosed_subset (inter_mem (inter_mem hV (hG.mem_nhds h0G)) (compl_singleton_mem_nhds haO.symm))
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := tail_disc hc.hu g2 g3 g1 hV'1
  refine ⟨N, hN1.mem_nhds hN2, fun d hd hav hτ => ?_⟩
  obtain ⟨s, hs, s', hs', t, ht, h1, h2⟩ := join_cand (g5 d hd hav) hc (hBv d hd) (g7 d hd hav).1 hO
    (fun i => by
      obtain ⟨σ, hσ⟩ := exists_seen (hcont.mono (g3 i).sub) (hinj.mono (g3 i).sub)
      exact hσ.simple.2 (g3 i).simple) hO0 hN1 hN3 hV'2 (fun x hx => (hV'3 hx).1.2) haG ha (fun h => (hV'3 h).2 rfl) hN4
    (fun T hT hTf hA x y hx hxy hy hs => by
      obtain ⟨i, n, r, hr, t, ht, h1⟩ := g6 d hd hav T hT hTf hA x y hx hxy hy hs
      have S1 := same_of_part hr.1 ht.1.le ht.2 hx.le hxy.le hy.le h1
      obtain ⟨r', t', r1, r2, r3, S2⟩ := pre_same (pre_map ((g4 i).2 n) (hcont.mono (g3 i).sub)) hr.1 ht.1.le ht.2
      exact ⟨i, r', t', r1, r2, r3, (Same.symm S2).trans S1⟩) hτ
  exact ⟨s, hs, s', hs', t, ht, h1.trans fun x hx => (hV'3 hx).1.1, h2⟩

end IGBlueprint.Lib.N47_3Fin
