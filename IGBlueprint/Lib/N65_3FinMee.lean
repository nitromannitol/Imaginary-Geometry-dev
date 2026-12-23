import IGBlueprint.Lib.N65_3FinMet
import IGBlueprint.Lib.N65_3FinJoi
import IGBlueprint.Lib.N65_3FinRoo

/-!
# Node 65.3: the stem case of the arrival

`stem_arrives`: if the arrival of the matching bank has one chord only and lands on the side of the stage, then the listed ray along its stem comes along
the new part to the joint, and it meets the listed ray along the old bank there with the height gap zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath Twin)
open IGBlueprint.Lib.N62_8Fin (Banked bv_mono bv_shift)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N64_4Fin (arr)
open IGBlueprint.Lib.N64_3Fin (outChart outLift chartStep)

/-- The property of `pair_banks`. -/
def Banks (d : Fusion) : Prop := ∀ (i : ℕ) (s : Side) (j : ℕ) (s' : Side), planeList i ∈ H → planeList j ∈ H →
  IsPath (lray d s i) ∧ ∀ τ ∈ (lray d s i).I, ∀ β ∈ (lray d s' j).I, (lray d s i).pos τ = (lray d s' j).pos β → ¬ (lray d s i).sameIn (lray d s' j) τ β →
    ∃ (A C : Passage) (τ' β' : ℝ), Twin (lray d s i) A τ τ' ∧ Twin (lray d s' j) C β β' ∧
      (∀ᶠ r in 𝓝 τ', Banked (dual d.K) (originalField d) A r) ∧ ∀ᶠ r in 𝓝 β', Banked (dual d.K) (originalField d) C r

/-- Near its time at an inner point the wall is on the reals. -/
theorem wall_nhds {f : ℂ → ℂ} {P : Passage} {σ : Side} {x δ : ℝ} {b : ℝ → ℝ} (hδ : 0 < δ) (hW : Wall f P σ x δ b) :
    ∀ᶠ r in 𝓝 (b x), P.pos r ∈ (fun y : ℝ => f (y : ℂ)) '' Ioo (x - δ) (x + δ) := by
  have hs : Icc (x - δ / 2) (x + δ / 2) ⊆ Ioo (x - δ) (x + δ) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have m1 : x - δ / 2 ∈ Ioo (x - δ) (x + δ) := hs ⟨le_rfl, by linarith⟩
  have m2 : x + δ / 2 ∈ Ioo (x - δ) (x + δ) := hs ⟨by linarith, le_rfl⟩
  have m0 : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  have g1 := hW.mono m1 m0 (by linarith)
  have g2 := hW.mono m0 m2 (by linarith)
  have hiv := intermediate_value_uIcc (a := x - δ / 2) (b := x + δ / 2) (f := b) (by rw [uIcc_of_le (by linarith)]; exact hW.cont.mono hs)
  rw [uIcc_of_le (show x - δ / 2 ≤ x + δ / 2 by linarith)] at hiv
  have hN : uIcc (b (x - δ / 2)) (b (x + δ / 2)) ∈ 𝓝 (b x) := by
    cases σ <;> simp only [Side.opp, Side.sign] at g1 g2
    · rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
    · rw [uIcc_of_ge (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hN] with r hr
  obtain ⟨y, hy, rfl⟩ := hiv hr
  exact ⟨y, hs hy, (hW.mem y (hs hy)).2⟩

theorem stem_arrives {d : Fusion} (hK : narrow d.K) (h : glue d) (hR : Rooted d) (hC : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d))
    {a : Arrival} (ha : a = arr d.K (Fusion.side d) (Fusion.side d) (rootSigned d.K 0 (Fusion.unsigned d))) (hr : a.regularHit) (hm : a.marked a.index)
    (S : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hT : ∃ T, N62_7Fin.LogLift a.z a.stem T)
    (hH : N62_2Fin.Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2)
    (hkn : N64_4Fin.Known d.K (Fusion.side d) (Fusion.side d) a (intrinsic d (Fusion.side d))) (hc : a.chosen = Fusion.side d) (h0 : a.turns = 0)
    (hF : Follows d a (Fusion.side d)) (hB : Banks d) : Arrives d := by
  unfold Arrives
  simp only [show col d .right = Fusion.side d from orient_right _]
  intro i hi x hx hxj τ hτ hRu
  set σ := Fusion.side d with hσ
  have ez : -(a.z)⁻¹ = Complex.I := by rw [ha]; show -(-Complex.I⁻¹)⁻¹ = _; rw [N64_4Fin.seedI, N64_4Fin.seedI]
  have ek : a.k = dual d.K := by rw [ha]; rfl
  obtain ⟨e1, ν, n1, n2, n3, n4, n5⟩ := stem_comes h hR hkn ez hc h0
  obtain ⟨δ₀, hδ₀, b, b0, b1, b2, b3⟩ := wall_joint h hx hxj hRu e1
  obtain ⟨δ, hδ, hL, hW⟩ := land_joint hC hδ₀ (b0.symm ▸ hτ) b1 b2 b3
  obtain ⟨j, hj, η, hη, ω, o1, o2, o3, o4⟩ := hF
  set P := lray d σ i with hP
  set Q := lray d σ j with hQ
  set f := localCoord (outChart d) with hf'
  have h11 : (1:ℝ) ∈ Icc (1 - η) 1 := ⟨by linarith [hη.1], le_rfl⟩
  refine ⟨j, hj, ω 1, σ, ?_, ?_⟩
  · obtain ⟨ε, hε, h5⟩ := Metric.continuousWithinAt_iff.1 (n1 1 ⟨zero_le_one, le_rfl⟩) η hη.1
    have hm' : MapsTo ν (Icc (max 0 (1 - ε / 2)) 1) (Icc (1 - η) 1) := fun z hz => by
      have hz' : z ∈ Icc (0:ℝ) 1 := ⟨(le_max_left _ _).trans hz.1, hz.2⟩
      have h6 := h5 hz' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.2, (le_max_right 0 (1 - ε / 2)).trans hz.1])
      rw [n3, Real.dist_eq, abs_lt] at h6
      exact ⟨by linarith [h6.1], (n4 hz').2⟩
    have hs : Icc (max 0 (1 - ε / 2)) 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left (le_max_left _ _)
    refine ⟨max 0 (1 - ε / 2), ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩, ω ∘ ν, o1.comp (n1.mono hs) hm', o2.comp (n2.mono hs) hm',
      congrArg ω n3, fun z hz => ?_⟩
    exact (o4 _ (hm' hz)).2.trans (n5 z (hs hz)).symm
  -- the corner
  obtain ⟨T, hT⟩ := hT
  obtain ⟨r₀, hr₀, L, hCr⟩ := corner_cht S hH.near hH.lift.1 hL σ.opp
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := bank_clock S (stem_nc hT) σ.opp
  obtain ⟨-, -, ε, hε, -, hbv⟩ := hm
  set D := a.port σ.opp - a.seam with hD
  have hD0 : σ.sign * D < 0 := by
    have key : ∀ s : Side, s.sign * (a.port s.opp - a.seam) < 0 := fun s => by
      obtain ⟨h3, h4⟩ := S.mid
      cases s with
      | left => show -1 * (a.port .right - a.seam) < 0; linarith
      | right => show 1 * (a.port .left - a.seam) < 0; linarith
    exact key σ
  have hDne : D ≠ 0 := by rintro e; rw [e] at hD0; simp at hD0
  have hDa : |D| = -(σ.sign * D) := by
    rcases N64_4Fin.sign_cases σ with e | e <;> rw [e] at hD0 ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hDp : 0 < |D| := abs_pos.2 hDne
  obtain ⟨ρ, hρ, h5⟩ := Metric.continuousWithinAt_iff.1 (k1 1 ⟨zero_le_one, le_rfl⟩) η hη.1
  set r := min r₀ (min ε (min (|D| / 2) (ρ * |D|))) with hrd
  have hr0 : 0 < r := lt_min hr₀ (lt_min hε (lt_min (by linarith) (mul_pos hρ hDp)))
  have r1 : r ≤ r₀ := min_le_left _ _
  have r2 : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r ≤ |D| / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have r4 : r ≤ ρ * |D| := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let m : ℝ → ℝ := fun y => 1 + y / D
  have hmy : ∀ y ∈ seg σ r, y / D = -(σ.sign * y / |D|) := fun y _ => by
    rw [hDa]
    have : σ.sign * D ≠ 0 := hD0.ne
    have hs : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
    field_simp
  have hmI : ∀ y ∈ seg σ r, m y ∈ Icc (0:ℝ) 1 ∧ dist (m y) 1 < ρ := fun y hy => by
    have h6 : σ.sign * y ∈ Ico 0 r := hy
    have h7 : 0 ≤ σ.sign * y / |D| := div_nonneg h6.1 hDp.le
    have h8 : σ.sign * y / |D| < 1 / 2 := by rw [div_lt_iff₀ hDp]; linarith [h6.2]
    have h9 : σ.sign * y / |D| < ρ := by rw [div_lt_iff₀ hDp]; linarith [h6.2]
    simp only [m, hmy y hy]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hκ : ∀ y ∈ seg σ r, κ (m y) ∈ Icc (1 - η) 1 := fun y hy => by
    obtain ⟨h6, h7⟩ := hmI y hy
    have h8 := h5 h6 h7
    rw [k4, Real.dist_eq, abs_lt] at h8
    exact ⟨by linarith [h8.1], (k3 h6).2⟩
  have hst : ∀ y ∈ seg σ r, a.stem.run (κ (m y)) = pt (opened a.stem a.port σ.opp (y : ℝ)) := fun y hy => by
    rw [k5 _ (hmI y hy).1, S.f_real]
    unfold opened
    congr 2
    rw [← Complex.ofReal_add]
    congr 1
    have h6 : m y * D = D + y := by simp only [m]; field_simp
    show a.seam + m y * D = _
    rw [h6, hD]; ring
  have h00 : (0:ℝ) ∈ seg σ r := by show σ.sign * 0 ∈ Ico 0 r; rw [mul_zero]; exact ⟨le_rfl, hr0⟩
  have m0 : m 0 = 1 := by simp [m]
  have c3 : ∀ y ∈ seg σ r, (ω ∘ κ ∘ m) y ∈ Q.I ∧ f (opened a.stem a.port σ.opp (y : ℝ)) = Q.pos ((ω ∘ κ ∘ m) y) := fun y hy => by
    obtain ⟨p1, p2⟩ := o4 _ (hκ y hy)
    refine ⟨p1, ?_⟩
    show value (outChart d (pt _)) = Q.pos (ω (κ (m y)))
    rw [← hst y hy, ← p2]; rfl
  have c4 : ∀ y : ℝ, σ.sign * y ∈ Ioo 0 r → 0 < (opened a.stem a.port σ.opp (y : ℝ)).im := fun y hy => by
    have hy' : y ∈ seg σ r := Ioo_subset_Ico_self hy
    have h6 : m y < 1 := by
      have : 0 < σ.sign * y / |D| := div_pos hy.1 hDp
      simp only [m, hmy y hy']; linarith
    have h7 : κ (m y) < 1 := k4 ▸ k2 (hmI y hy').1 ⟨zero_le_one, le_rfl⟩ h6
    have h8 := S.run_half ⟨(k3 (hmI y hy').1).1, h7⟩
    rw [hst y hy'] at h8
    obtain ⟨w, hw, e⟩ := h8
    exact N65_3Fin_pt e ▸ hw
  have c1 : ContinuousOn (ω ∘ κ ∘ m) (seg σ r) := o1.comp (k1.comp (by fun_prop) fun y hy => (hmI y hy).1) hκ
  have c2 : StrictMonoOn (fun y => σ.opp.sign * (ω ∘ κ ∘ m) y) (seg σ r) := fun y hy z hz hyz => by
    have key : ∀ y ∈ seg σ r, ∀ z ∈ seg σ r, m y < m z → ω (κ (m y)) < ω (κ (m z)) := fun y hy z hz hh =>
      o2 (hκ y hy) (hκ z hz) (k2 (hmI y hy).1 (hmI z hz).1 hh)
    show σ.opp.sign * ω (κ (m y)) < σ.opp.sign * ω (κ (m z))
    clear_value D
    cases hs : σ with
    | left =>
      have h6 : 0 < D := by rw [hs] at hD0; simp only [Side.sign] at hD0; linarith
      have := key y hy z hz (by simp only [m]; linarith [div_lt_div_of_pos_right hyz h6])
      simp only [Side.opp, Side.sign]; linarith
    | right =>
      have h6 : D < 0 := by rw [hs] at hD0; simp only [Side.sign] at hD0; linarith
      have := key z hz y hy (by simp only [m]; linarith [div_lt_div_of_neg_of_lt h6 hyz])
      simp only [Side.opp, Side.sign]; linarith
  -- the common point
  have hx0 : a.x ∈ Ioo (a.x - δ) (a.x + δ) := ⟨by linarith, by linarith⟩
  have t0 : (ω ∘ κ ∘ m) 0 = ω 1 := by show ω (κ (m 0)) = _; rw [m0, k4]
  have hPQ : P.pos τ = Q.pos (ω 1) := by
    have h6 := (hW.mem _ hx0).2
    have h7 := (c3 0 h00).2
    rw [Complex.ofReal_zero, hCr.zero, t0] at h7
    rw [← b0, ← h6]; exact h7
  have hτI : τ ∈ P.I := by have := (hW.mem _ hx0).1; rwa [b0] at this
  have hβI : ω 1 ∈ Q.I := (o4 1 h11).1
  obtain ⟨pP, hBB⟩ := hB i σ j σ hi hj
  have pQ : IsPath Q := (hB j σ i σ hj hi).1
  have hns : ¬ P.sameIn Q τ (ω 1) := by
    refine apart pP pQ hτI hβI (b0 ▸ wall_nhds hδ hW) (Eventually.frequently ?_)
    have h6 : 1 - η < 1 := by linarith [hη.1]
    have h7 : ω (1 - η) < ω 1 := o2 ⟨le_rfl, h6.le⟩ h11 h6
    filter_upwards [Ioo_mem_nhdsLT h7] with q hq
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc h6.le o1 (Ioo_subset_Icc_self hq)
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun e => by rw [e] at hq; exact lt_irrefl _ hq.2
    rintro ⟨y, hy, e⟩
    obtain ⟨z, hz, ez'⟩ := S.run_half ⟨(show 0 ≤ t by linarith [ht.1, hη.2]), ht1⟩
    have h8 : f z = Q.pos (ω t) := by
      show value (outChart d (pt z)) = _
      rw [ez', ← (o4 t ht).2]; rfl
    have h9 := hL.inj (Or.inr ⟨y, hy, rfl⟩) (Or.inl hz) (e.trans h8.symm)
    have : 0 < z.im := hz
    rw [← h9] at this; simp at this
  obtain ⟨A, C, τ', β', tA, tC, bA, bC⟩ := hBB τ hτI (ω 1) hβI hPQ hns
  -- the boundary values
  have hv : a.c = arriveHeight (dual d.K) a.index σ.opp := by
    subst ha; exact stem_value hK hr hc h0
  have hfd := stem_field hC hH ek (by rw [ha]; exact N64_3Fin.centered_root _)
  have hfd' : coordField hWin (fun z => f (hf a.stem z)) (fun z => outLift d (hf a.stem z) + a.stem.hydroArg z) (chi (dual d.K)) (originalField d) =
      shift a.unzipped (-(a.θ * chi (dual d.K))) := by
    rw [hfd, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  have w1 := (hbv σ.opp).2
  have w2 := (hbv σ.opp).1
  rw [ek, ← hv] at w1
  have hsg : σ.opp.sign = -σ.sign := (show ∀ s : Side, s.opp.sign = -s.sign from fun s => by cases s <;> simp [Side.opp, Side.sign]) σ
  have hS := corner_gap (P := P) (Q := Q) (b := b) (v := a.c + -(a.θ * chi (dual d.K))) (N56_9Fin.flowing_dual hK.1) (hCr.small hr0 r1) hL hH.near.diff hH.near.inj
    (fun w hw => (hH.bij.mapsTo hw).1) hH.lift.1.1 hW c1 c2 c3 c4 (b0.symm ▸ tA) (t0.symm ▸ tC) bA bC (by rw [hP, hQ, lray_offset, lray_offset])
    (by
      rw [hfd']
      refine bv_mono (bv_shift w1) fun y hy => ?_
      have hy : σ.sign * (y - a.port σ.opp) ∈ Ioo 0 r := hy
      show σ.opp.sign * (a.port σ.opp - y) ∈ Ioo 0 ε
      rw [hsg]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (by
      rw [hfd']
      refine bv_mono (bv_shift w2) fun y hy => ?_
      exact ⟨hy.1, hy.2.trans_le r2⟩)
  rw [b0, t0] at hS
  exact hS

/-- What is used about the arrival of the matching bank. -/
def ArrOk (K : ℝ) (s : Side) (h : HField) : Prop :=
  let a := arr K s s (rootSigned K 0 h)
  a.regularHit ∧ a.marked a.index ∧ N62_7Fin.Slit a.stem a.z a.x a.port a.seam ∧ (∃ T, N62_7Fin.LogLift a.z a.stem T) ∧
    N62_2Fin.Hyd a.z a.ray a.stem a.x a.corners.1 a.corners.2 ∧ N64_4Fin.Known K s s a (N57_2Fin.rootBanks K s Complex.I h s)

theorem arr_ok (h35 : Open35_3) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) {K : ℝ} (hK : narrow K) (s : Side) :
    ∀ᵐ h ∂s.rootLaw K, ArrOk K s h := by
  have hk := N56_9Fin.flowing_dual hK.1
  have hb : ((s.rootWord K).outerSteps K).valid := N47_2Fin.outerSteps_valid K _
  obtain ⟨M, -, -, hM⟩ := N62_5Fin.ae_core (θ := s.θ + π - π) hk hb (N62_7Fin.seed_mem N64_4Fin.I_mem)
  rw [← N56_9Fin.out_law] at hM
  have h1 : ∀ᵐ g ∂N49_2Fin.JR K s, (arr K s s g).regularHit → N62_2Fin.Hyd (arr K s s g).z (arr K s s g).ray (arr K s s g).stem (arr K s s g).x
      (arr K s s g).corners.1 (arr K s s g).corners.2 :=
    (ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable hM).mono fun g hg hr => (hg hr).hyd
  filter_upwards [to_signed hK s (N64_4Fin.reg_ae h63 hK s s), to_signed hK s (N64_4Fin.slit_ae h63 hK s s), to_signed hK s (N64_4Fin.lift_ae h63 hK s s),
    to_signed hK s h1, to_signed hK s (N64_4Fin.known_ae h35 (N64_4Fin.rootLift_of h57) h63 hK s s)] with h a1 a2 a3 a4 a5
  have e : N57_2Fin.rootBanks K s Complex.I h = N56_9Fin.geometricBanks K (s.rootWord K) Complex.I (rootSigned K 0 h) := by
    unfold N57_2Fin.rootBanks; rw [N64_4Fin.seedI]; rfl
  unfold ArrOk
  rw [e]
  exact ⟨a1.hit, a1.jump.1, a2, a3, a4 a1.hit, a5⟩

/-- The arrival of the matching bank has one chord only and lands on the side of the stage. -/
def StemCase (d : Fusion) : Prop := (arr d.K (Fusion.side d) (Fusion.side d) (rootSigned d.K 0 (Fusion.unsigned d))).chosen = Fusion.side d

/-- **The arrival at the joint, in the stem case.** -/
theorem stem_case (h35 : Open35_3) (h57 : N57_2Fin.Statement) (h60 : N60_1Fin.Statement) (h63 : N63_7Fin.Goal) {K : ℝ} {w : Word} {u : ℂ}
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      glue d → StemCase d → Arrives d := by
  filter_upwards [N57_2Fin.avg_ae h35 hK hw hu (R := ArrOk K) fun s => arr_ok h35 h57 h63 hK s,
    ae_all_iff.2 (stem_follows h35 h57 h60 h63 hK hw hu), N51_1Fin.Krn.tgt_ae h35 hK hw hu, rootStep h35 h57 K w u hK hw hu, pair_banks u hK]
    with g a1 a2 a3 a4 a5
  intro d h hc
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a1
  exact stem_arrives (d := d) hK h a4 a3.ck rfl b1 b2 b3 b4 b5 b6 hc (b6.same hc).2 (a2 _) a5

end IGBlueprint.Lib.N65_3Fin
