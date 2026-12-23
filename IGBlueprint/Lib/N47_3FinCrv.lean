import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N17_2Glue

/-!
# Node 47.3: curves which agree after small beginnings

`cut_common`: a common piece of two curves may be cut at any time of one of them. `Joined A V X Y`: the two curves agree after beginnings
in `V \ A`. `dist_le_of_joined`: then their Fréchet distance is at most the diameter of `V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N43_4Fin
open IGBlueprint.Lib.N47_2Fin (part_of aff_mem no_rest run_mem)

local notation "𝕀" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem run_part_zero (c : Curve) (a b : ℝ) : (c.part a b).start = c.run a := by
  have h : ContinuousOn (fun s => c.run (a + (b - a) * s)) 𝕀 := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  refine (N4_3Rep.start_ofFun h).trans ?_
  simp

theorem run_part_one (c : Curve) (a b : ℝ) : (c.part a b).finish = c.run b := by
  have h : ContinuousOn (fun s => c.run (a + (b - a) * s)) 𝕀 := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  let p : RawCurve := ⟨fun u => c.run (a + (b - a) * u), h.domRestrict⟩
  have hp : c.part a b = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [hp, N4_3Rep.finish_ofRaw]
  show c.run (a + (b - a) * ((1 : unitInterval) : ℝ)) = _
  simp

theorem trace_part (c : Curve) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : (c.part a b).trace = c.run '' Icc a b :=
  N15_1.trace_part c ha hab hb

/-- **A common piece may be cut at any time of the second curve.** -/
theorem cut_common {X Y : Curve} {a a' b b' : ℝ} (hbb : b ≤ b') (haa : a ≤ a') (h : X.part a a' = Y.part b b')
    (hn : (Y.part b b').Nontrivial) {c : ℝ} (hc : c ∈ Icc b b') :
    ∃ c' ∈ Icc a a', X.part a c' = Y.part b c ∧ X.part c' a' = Y.part c b' ∧ X.run c' = Y.run c := by
  set P := X.part a a' with hP
  set F : ℝ → Sph := fun s => X.run (a + (a' - a) * s) with hF
  set G : ℝ → Sph := fun s => Y.run (b + (b' - b) * s) with hG
  have cF : ContinuousOn F 𝕀 := ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  have cG : ContinuousOn G 𝕀 := ((N17_2Window.continuous_run Y).comp (by fun_prop)).continuousOn
  have hPF : P = Curve.ofFun F := rfl
  have hPG : P = Curve.ofFun G := h
  have key : ∀ {J : ℝ → Sph}, ContinuousOn J 𝕀 → P = Curve.ofFun J → ∃ x ∈ 𝕀, ∃ y ∈ 𝕀, J x ≠ J y := fun {J} hJ hPJ => by
    rw [← h, hPJ] at hn
    obtain ⟨p, hp, q, hq, hpq⟩ := hn
    rw [N5_2.trace_ofFun hJ] at hp hq
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    exact ⟨x, hx, y, hy, hpq⟩
  obtain ⟨φ, hφ⟩ := exists_clock cF (key cF hPF)
  obtain ⟨ψ, hψ⟩ := exists_clock cG (key cG hPG)
  rw [← hPF] at hφ
  rw [← hPG] at hψ
  have hlt : b < b' := hbb.lt_of_ne fun e => by
    obtain ⟨x, -, y, -, hxy⟩ := key cG hPG
    exact hxy (by simp only [hG, e, sub_self, zero_mul])
  have hd : 0 < b' - b := sub_pos.2 hlt
  set y := (c - b) / (b' - b) with hy
  have ey : b + (b' - b) * y = c := by rw [hy, mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  have my : y ∈ 𝕀 := ⟨div_nonneg (by linarith [hc.1]) hd.le, (div_le_one hd).2 (by linarith [hc.2])⟩
  obtain ⟨x, mx, ex⟩ := hφ.surj (hψ.mem my)
  have half : ∀ {J : ℝ → Sph} {σ : ℝ → ℝ} (_ : Clock P J σ) {p q : ℝ} (_ : 0 ≤ p) (_ : p ≤ q) (_ : q ≤ 1),
      P.part (σ p) (σ q) = Curve.ofFun fun s => J (p + (q - p) * s) := fun {J σ} hσ {p q} h1 h2 h3 =>
    part_of h2 hσ.cont.continuousOn (hσ.mono.monotoneOn _) fun t ht => hσ.run t ⟨h1.trans ht.1, ht.2.trans h3⟩
  refine ⟨a + (a' - a) * x, aff_mem haa mx, ?_, ?_, ?_⟩
  · have h1 := half hφ le_rfl mx.1 mx.2
    have h2 := half hψ le_rfl my.1 my.2
    rw [hφ.zero, ex] at h1
    rw [hψ.zero, h1] at h2
    refine Eq.trans (N1_2.ofFun_congr fun s _ => ?_) (h2.trans (N1_2.ofFun_congr fun s _ => ?_))
    · simp only [hF]; congr 1; ring
    · simp only [hG]; congr 1; rw [← ey]; ring
  · have h1 := half hφ mx.1 mx.2 le_rfl
    have h2 := half hψ my.1 my.2 le_rfl
    rw [hφ.one, ex] at h1
    rw [hψ.one, h1] at h2
    refine Eq.trans (N1_2.ofFun_congr fun s _ => ?_) (h2.trans (N1_2.ofFun_congr fun s _ => ?_))
    · simp only [hF]; congr 1; ring
    · simp only [hG]; congr 1; rw [← ey]; ring
  · have h1 := hφ.run x mx
    have h2 := hψ.run y my
    rw [ex, h2] at h1
    simp only [hF, hG, ey] at h1
    exact h1.symm

/-- The two curves agree after beginnings in `V \ A`. -/
def Joined (A V : Set Sph) (X Y : Curve) : Prop := ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
  (X.part 0 s).trace ∪ (Y.part 0 t).trace ⊆ V \ A ∧ X.part s 1 = Y.part t 1

theorem Joined.symm {A V : Set Sph} {X Y : Curve} (h : Joined A V X Y) : Joined A V Y X := by
  obtain ⟨s, hs, t, ht, h1, h2⟩ := h
  exact ⟨t, ht, s, hs, by rwa [union_comm], h2.symm⟩

theorem Joined.mono {A A' V V' : Set Sph} {X Y : Curve} (h : Joined A V X Y) (hV : V \ A ⊆ V' \ A') : Joined A' V' X Y := by
  obtain ⟨s, hs, t, ht, h1, h2⟩ := h
  exact ⟨s, hs, t, ht, h1.trans hV, h2⟩

theorem Joined.finish {A V : Set Sph} {X Y : Curve} (h : Joined A V X Y) : X.finish = Y.finish := by
  obtain ⟨s, -, t, -, -, h2⟩ := h
  have := congrArg Curve.finish h2
  rwa [run_part_one, run_part_one] at this

/-- **Curves which agree outside a small set are close.** -/
theorem dist_le_of_joined {A V : Set Sph} {X Y : Curve} {ε : ℝ} (hV : ∀ x ∈ V, ∀ y ∈ V, sdist x y ≤ ε) (h : Joined A V X Y) :
    dist X Y ≤ ε := by
  obtain ⟨s, hs, t, ht, h1, h2⟩ := h
  have hX : (X.part 0 s).trace ⊆ V := (subset_union_left.trans h1).trans sdiff_subset
  have hY : (Y.part 0 t).trace ⊆ V := (subset_union_right.trans h1).trans sdiff_subset
  have hx : X.run 0 ∈ V := hX (by rw [trace_part X le_rfl hs.1.le hs.2.le]; exact ⟨0, ⟨le_rfl, hs.1.le⟩, rfl⟩)
  have h0 : 0 ≤ ε := (sdist_self (X.run 0)).symm.le.trans (hV _ hx _ hx)
  have data : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → N17_2Glue.Data {0, 1} (fun i => if i = 0 then 0 else r) fun i => if i = 0 then r else 1 := by
    intro r hr
    refine ⟨?_, ?_, ?_⟩
    · rintro i (rfl | rfl) <;> norm_num [hr.1, hr.2, hr.1.le, hr.2.le]
    · rintro i (rfl | rfl) j (rfl | rfl) hij <;> norm_num at hij <;> norm_num
    · intro a b ha hab hb
      by_cases h : a < r
      · refine ⟨0, by simp, (a + min b r) / 2, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num <;>
          linarith [min_le_left b r, min_le_right b r, lt_min hab h, hr.1]
      · push Not at h
        refine ⟨1, by simp, (a + b) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> norm_num <;> linarith
  refine N17_2Glue.fd_le_of_pieces (data hs) (data ht) ?_ ?_
  · rintro i (rfl | rfl) j (rfl | rfl) hij <;> norm_num at hij <;> norm_num [hs.1, ht.1, hs.2, ht.2, hs.1.not_ge, ht.1.not_ge]
  · rintro i (rfl | rfl)
    · refine (N17_2Glue.fd_le_sDiam (K := V) (by simpa using hX) (by simpa using hY) ⟨ε, ?_⟩).trans ?_
      · rintro _ ⟨x, hx, y, hy, rfl⟩; exact hV x hx y hy
      · refine csSup_le ⟨_, _, hx, _, hx, rfl⟩ ?_
        rintro _ ⟨x, hx, y, hy, rfl⟩; exact hV x hx y hy
    · show (X.part s 1).fd (Y.part t 1) ≤ ε
      rw [h2, ← dist_eq_fd, dist_self]; exact h0

/-! ### Limits -/

/-- A raw curve as a function on the reals. -/
def lineOf (f : RawCurve) (x : ℝ) : Sph := f (projIcc 0 1 zero_le_one x)

theorem continuous_lineOf (f : RawCurve) : Continuous (lineOf f) := f.continuous.comp continuous_projIcc

theorem ofFun_lineOf (f : RawCurve) : Curve.ofFun (lineOf f) = Curve.ofRaw f :=
  N1_2.ofFun_eq_ofRaw fun u => by unfold lineOf; rw [projIcc_val]

theorem ofFun_partOf (f : RawCurve) (a : ℝ) :
    (Curve.ofFun fun s => lineOf f (a + (1 - a) * s)) = Curve.ofRaw (CurveMeas.partOf f a 1) :=
  N1_2.ofFun_eq_ofRaw fun _ => rfl

/-- **The tails of a curve seen on a raw curve.** -/
theorem exists_raw_clock {f : RawCurve} {X : Curve} (hf : Curve.ofRaw f = X) (hX : X.start ≠ X.finish) :
    ∃ φ, Clock X (lineOf f) φ ∧ ∀ x ∈ 𝕀, X.part (φ x) 1 = Curve.ofRaw (CurveMeas.partOf f x 1) := by
  have h1 : X.start = f 0 := by rw [← hf]; exact N4_3Rep.start_ofRaw f
  have h2 : X.finish = f 1 := by rw [← hf]; exact N4_3Rep.finish_ofRaw f
  have e0 : lineOf f 0 = f 0 := congrArg f (projIcc_left (a := (0 : ℝ)) (b := 1) zero_le_one)
  have e1 : lineOf f 1 = f 1 := congrArg f (projIcc_right (a := (0 : ℝ)) (b := 1) zero_le_one)
  obtain ⟨φ, hφ⟩ := exists_clock (continuous_lineOf f).continuousOn
    ⟨0, mem0, 1, mem1, by rw [e0, e1, ← h1, ← h2]; exact hX⟩
  rw [ofFun_lineOf, hf] at hφ
  refine ⟨φ, hφ, fun x hx => ?_⟩
  have h3 := part_of hx.2 hφ.cont.continuousOn (hφ.mono.monotoneOn _) fun t ht => hφ.run t ⟨hx.1.trans ht.1, ht.2⟩
  rw [hφ.one] at h3
  rw [h3, ofFun_partOf]

/-- **Common tails pass to the limit.** -/
theorem limit_tails {X Y : Curve} {G : ℕ → Curve} (hG : Tendsto G atTop (𝓝 X)) (hX : X.start ≠ X.finish) {W : Set Sph}
    (hW : IsClosed W) (h : ∀ n, ∃ s ∈ 𝕀, ∃ t ∈ 𝕀, (G n).run '' Icc 0 s ⊆ W ∧ Y.run '' Icc 0 t ⊆ W ∧ (G n).part s 1 = Y.part t 1) :
    ∃ s ∈ 𝕀, ∃ t ∈ 𝕀, X.run '' Icc 0 s ⊆ W ∧ Y.run '' Icc 0 t ⊆ W ∧ X.part s 1 = Y.part t 1 := by
  set f := X.rep with hf
  have ef : Curve.ofRaw f = X := CurveMeas.ofRaw_rep X
  -- raw curves near `f`
  have h1 : ∀ n, ∃ g : RawCurve, Curve.ofRaw g = G n ∧ ∀ x, sdist (f x) (g x) < dist X (G n) + 1 / (n + 1) := fun n =>
    exists_close f (G n) _ (by rw [ef]; exact lt_add_of_pos_right _ (by positivity))
  choose g hg hgd using h1
  have hgf : Tendsto g atTop (𝓝 f) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (f := fun n => dist (g n) f)
      (g := fun n : ℕ => dist X (G n) + 1 / ((n : ℝ) + 1)) (fun n => dist_nonneg (x := g n) (y := f)) (fun n => ?_) ?_)
    · rw [dist_comm]
      have h4 : 0 ≤ dist X (G n) + 1 / ((n : ℝ) + 1) := add_nonneg dist_nonneg (by positivity)
      exact (ContinuousMap.dist_le h4).2 fun x => (dist_le_sdist (f x) (g n x)).trans (hgd n x).le
    · have h2 : Tendsto (fun n => dist X (G n)) atTop (𝓝 0) := by
        have h5 : Tendsto (fun n => dist (G n) X) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hG
        exact h5.congr fun n => dist_comm (G n) X
      simpa using h2.add tendsto_one_div_add_atTop_nhds_zero_nat
  -- eventually the ends differ
  have h2 : ∀ᶠ n in atTop, (G n).start ≠ (G n).finish := by
    have a := (N4_3Start.continuous_start.tendsto X).comp hG
    have b := (N17_2Ends.continuous_finish.tendsto X).comp hG
    exact (a.prodMk_nhds b).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hX)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h2
  have h3 : ∀ n, ∃ p : ℝ × ℝ, p ∈ 𝕀 ×ˢ 𝕀 ∧ Curve.ofRaw (CurveMeas.partOf (g (n + n₀)) p.1 1) = Y.part p.2 1 ∧
      (∀ x ∈ Icc 0 p.1, lineOf (g (n + n₀)) x ∈ W) ∧ ∀ x ∈ Icc 0 p.2, Y.run x ∈ W := fun n => by
    obtain ⟨s, hs, t, ht, a1, a2, a3⟩ := h (n + n₀)
    obtain ⟨φ, hφ, hp⟩ := exists_raw_clock (hg (n + n₀)) (hn₀ _ (Nat.le_add_left _ _))
    obtain ⟨x, hx, rfl⟩ := hφ.surj hs
    refine ⟨(x, t), ⟨hx, ht⟩, (hp x hx).symm.trans a3, fun y hy => ?_, fun y hy => a2 ⟨y, hy, rfl⟩⟩
    have hy' : y ∈ 𝕀 := ⟨hy.1, hy.2.trans hx.2⟩
    rw [← hφ.run y hy']
    exact a1 ⟨φ y, ⟨(hφ.mem hy').1, hφ.mono hy.2⟩, rfl⟩
  choose p hp hp1 hp2 hp3 using h3
  obtain ⟨q, hq, ψ, hψ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hp
  have hg' : Tendsto (fun n => g (ψ n + n₀)) atTop (𝓝 f) :=
    hgf.comp ((tendsto_add_atTop_nat n₀).comp hψ.tendsto_atTop)
  have l1 : Tendsto (fun n => (p (ψ n)).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
  have l2 : Tendsto (fun n => (p (ψ n)).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
  obtain ⟨φ, hφ, hpart⟩ := exists_raw_clock ef hX
  have hφ0 := hφ.zero
  have wX : ∀ x ∈ Icc 0 q.1, lineOf f x ∈ W := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ 𝕀, q.1 * y = x := by
      rcases hx.1.eq_or_lt with e | e
      · exact ⟨0, mem0, by rw [mul_zero, e]⟩
      · have : 0 < q.1 := e.trans_le hx.2
        exact ⟨x / q.1, ⟨div_nonneg hx.1 this.le, (div_le_one this).2 hx.2⟩, mul_div_cancel₀ _ this.ne'⟩
    refine hW.mem_of_tendsto (b := atTop) (f := fun n => lineOf (g (ψ n + n₀)) ((p (ψ n)).1 * y)) ?_ (Eventually.of_forall fun n => ?_)
    · have h4 : Tendsto (fun n => projIcc (0 : ℝ) 1 zero_le_one ((p (ψ n)).1 * y)) atTop (𝓝 (projIcc 0 1 zero_le_one (q.1 * y))) :=
        (continuous_projIcc.tendsto _).comp (l1.mul_const y)
      exact (ContinuousEval.continuous_eval.tendsto (f, _)).comp (hg'.prodMk_nhds h4)
    · have h5 := (hp (ψ n)).1
      exact hp2 _ _ ⟨mul_nonneg h5.1 hy.1, mul_le_of_le_one_right h5.1 hy.2⟩
  refine ⟨φ q.1, hφ.mem hq.1, q.2, hq.2, ?_, ?_, ?_⟩
  · rw [← hφ0, hφ.image le_rfl hq.1.1 hq.1.2]
    rintro _ ⟨x, hx, rfl⟩; exact wX x hx
  · rintro _ ⟨x, hx, rfl⟩
    have hy : ∃ y ∈ 𝕀, q.2 * y = x := by
      rcases hx.1.eq_or_lt with e | e
      · exact ⟨0, mem0, by rw [mul_zero, e]⟩
      · have : 0 < q.2 := e.trans_le hx.2
        exact ⟨x / q.2, ⟨div_nonneg hx.1 this.le, (div_le_one this).2 hx.2⟩, mul_div_cancel₀ _ this.ne'⟩
    obtain ⟨y, hy, rfl⟩ := hy
    refine hW.mem_of_tendsto (b := atTop) (f := fun n => Y.run ((p (ψ n)).2 * y))
      (((N17_2Window.continuous_run Y).tendsto _).comp (l2.mul_const y)) (Eventually.of_forall fun n => ?_)
    have h5 := (hp (ψ n)).2
    exact hp3 _ _ ⟨mul_nonneg h5.1 hy.1, mul_le_of_le_one_right h5.1 hy.2⟩
  · rw [hpart _ hq.1]
    have t1 : Tendsto (fun n => Curve.ofRaw (CurveMeas.partOf (g (ψ n + n₀)) (p (ψ n)).1 1)) atTop
        (𝓝 (Curve.ofRaw (CurveMeas.partOf f q.1 1))) :=
      ((continuous_ofRaw.comp CurveMeas.continuous_partOf).tendsto (f, q.1, 1)).comp
        (hg'.prodMk_nhds (l1.prodMk_nhds tendsto_const_nhds))
    have t2 : Tendsto (fun n => Y.part (p (ψ n)).2 1) atTop (𝓝 (Y.part q.2 1)) := by
      have h6 : ∀ a, Y.part a 1 = Curve.ofRaw (CurveMeas.partOf Y.rep a 1) := fun a => CurveMeas.part_eq_partOf Y a 1
      simp only [h6]
      exact ((continuous_ofRaw.comp CurveMeas.continuous_partOf).tendsto (Y.rep, q.2, 1)).comp
        (tendsto_const_nhds.prodMk_nhds (l2.prodMk_nhds tendsto_const_nhds))
    exact tendsto_nhds_unique t1 (t2.congr fun n => (hp1 (ψ n)).symm)

end IGBlueprint.Lib.N47_3Fin
