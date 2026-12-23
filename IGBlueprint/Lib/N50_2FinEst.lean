import IGBlueprint.Lib.N50_2FinEmr
import IGBlueprint.Lib.N62_2FinEnd
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 50.2, `TailStep`: rays which go on together have curves with the same tail

`Rd z x I c q φ E κ`: the curve `c` of the path `x` in the clock `κ`. `rd_ae`: the curve of a ray is of this form. `tail_eq`: if two paths meet
(`Mrg`), their curves have the same tail. The rays may touch themselves, so the tails are compared as traversals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin.TailE

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.N43_3Fin (exists_clk whl whl_cont whl_mid whl_zero whl_one limit_whole limit_unique)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked ofFun_reparam)
open IGBlueprint.Lib.N47_2Fin (part_of)
open IGBlueprint.Lib.N60_4Fin (part_tr)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- The curve `c` of the path `x`, with its clocks. -/
structure Rd (z : ℂ) (x : ℝ → ℂ) (I : Set ℝ) (c : Curve) (q : Sph) (φ E κ : ℝ → ℝ) : Prop where
  clk : N43_3Fin.Clk I φ E
  cont : Continuous (whl z x q φ)
  eq : c = Curve.ofFun (whl z x q φ)
  clo : Clocked (whl z x q φ) κ
  inn : ∀ t ∈ I, pt (x t) ∈ half
  front : q ∉ half
  down : ∀ t ∈ I, ∀ s ≤ t, s ∈ I

theorem rd_ae (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∃ q φ E κ, Rd z (Xr k θ b z h) (Lv k θ b z h) (halfPath k θ b z h) q φ E κ := by
  filter_upwards [ae_fine_half (θ := θ) hk hb hz, landStep N31_2Fin.n31_2 k θ b z hk hb hz] with h hf ⟨q, hq, hl⟩
  have hP := path_of_fine hf
  have hw := hf.walks
  have hd : ∀ t ∈ Lv k θ b z h, ∀ s ≤ t, s ∈ Lv k θ b z h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hl) hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin z) (halfRay k θ b z h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z (halfRay k θ b z h)) (trk_fine hf)
  have he : halfPath k θ b z h = Curve.ofRaw (N43_3Fin.whole z (Xr k θ b z h) q φ hcont) :=
    limit_unique (Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay k θ b z h)) c)
      ⟨_, hlim⟩) hlim
  have h1 : Curve.ofFun (whl z (Xr k θ b z h) q φ) = halfPath k θ b z h := by
    rw [he]; exact N1_2.ofFun_eq_ofRaw fun u => rfl
  obtain ⟨κ, hκ⟩ := exists_clocked hcont.continuousOn
  refine ⟨q, φ, E, κ, hc, hcont, h1.symm, hκ, fun t ht => ⟨_, hP.maps ht, rfl⟩, fun hin => ?_, hd⟩
  have ho : IsOpen half := N17_2Far.isOpen_half
  rw [frontier, ho.interior_eq] at hq
  exact hq.2 hin

section Tail

variable {x y : ℝ → ℂ} {I J : Set ℝ} {c d : Curve} {q q' : Sph} {φ E κ φ' E' κ' : ℝ → ℝ} {a v : ℂ}

theorem Rd.run (h : Rd a x I c q φ E κ) {t : ℝ} (ht : t ∈ I) : c.run (κ (E t)) = pt (x t) := by
  have h1 := (h.clk.back t ht)
  rw [h.eq, h.clo.run _ (Ioo_subset_Icc_self h1.1), whl_mid h1.1, h1.2]

theorem Rd.start (h : Rd a x I c q φ E κ) : c.run 0 = pt a := by
  have := h.clo.run 0 ⟨le_rfl, zero_le_one⟩
  rw [h.clo.zero, whl_zero, ← h.eq] at this; exact this

theorem Rd.finish (h : Rd a x I c q φ E κ) : c.run 1 = q := by
  have := h.clo.run 1 ⟨zero_le_one, le_rfl⟩
  rw [h.clo.one, whl_one, ← h.eq] at this; exact this

theorem Rd.lt_one (h : Rd a x I c q φ E κ) {t : ℝ} (ht : t ∈ I) : κ (E t) < 1 := by
  have h1 := h.clk.back t ht
  refine lt_of_le_of_ne (h.clo.maps (Ioo_subset_Icc_self h1.1)).2 fun e => ?_
  have h2 := h.run ht
  rw [e, h.finish] at h2
  exact h.front (h2 ▸ h.inn t ht)

theorem Rd.pos (h : Rd a x I c q φ E κ) {t : ℝ} (ht : t ∈ I) (hn : x t ≠ a) : 0 < κ (E t) := by
  have h1 := h.clk.back t ht
  refine lt_of_le_of_ne (h.clo.maps (Ioo_subset_Icc_self h1.1)).1 fun e => ?_
  have h2 := h.run ht
  rw [← e, h.start] at h2
  exact hn (OnePoint.coe_injective h2).symm

theorem Rd.part (h : Rd a x I c q φ E κ) {u w : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ 1) :
    c.part (κ u) (κ w) = Curve.ofFun fun s => whl a x q φ (u + (w - u) * s) := by
  have hs : Icc u w ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu hw
  exact part_of huw (h.clo.cont.mono hs) (h.clo.mono.mono hs) fun t ht => by rw [h.eq]; exact h.clo.run t (hs ht)

/-- The first piece is in the set where the path has been. -/
theorem Rd.low (h : Rd a x I c q φ E κ) {t : ℝ} (ht : t ∈ I) {S : Set ℂ} (ha : a ∈ S) (hS : ∀ r ≤ t, x r ∈ S) :
    (c.part 0 (κ (E t))).trace ⊆ pt '' S := by
  have h1 := h.clk.back t ht
  have hE := Ioo_subset_Icc_self h1.1
  rw [part_tr c le_rfl (h.clo.maps hE).1 (h.clo.maps hE).2]
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨u, hu, rfl⟩ := h.clo.surj ⟨hr.1, hr.2.trans (h.clo.maps hE).2⟩
  have e : c.run (κ u) = whl a x q φ u := by rw [h.eq]; exact h.clo.run u hu
  rcases le_total u (E t) with hle | hle
  · rw [e]
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0, whl_zero]; exact ⟨a, ha, rfl⟩
    · have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨h0, hle.trans_lt h1.1.2⟩
      rw [whl_mid hu1]
      exact ⟨_, hS _ (h1.2 ▸ h.clk.mono.monotoneOn hu1 h1.1 hle), rfl⟩
  · rw [show κ u = κ (E t) from le_antisymm hr.2 (h.clo.mono hE hu hle), h.run ht]
    exact ⟨_, hS t le_rfl, rfl⟩

/-- **The common piece.** -/
theorem mid (h : Rd a x I c q φ E κ) (h' : Rd v y J d q' φ' E' κ') {s t T T' : ℝ} (hs : s ∈ I) (ht : t ∈ J) (hT : T ∈ I) (hT' : T' ∈ J)
    (hsT : s < T) (htT : t < T') (e : Ici s ≃o Ici t) (he : (e ⟨T, hsT.le⟩ : ℝ) = T') (hxy : ∀ r : Ici s, (r : ℝ) ≤ T → y (e r) = x r) :
    c.part (κ (E s)) (κ (E T)) = d.part (κ' (E' t)) (κ' (E' T')) := by
  have a1 := h.clk.back s hs
  have a2 := h.clk.back T hT
  have b1 := h'.clk.back t ht
  have b2 := h'.clk.back T' hT'
  have A : E s < E T := (h.clk.lt_iff a1.1 hT).1 (by rwa [a1.2])
  have B : E' t < E' T' := (h'.clk.lt_iff b1.1 hT').1 (by rwa [b1.2])
  rw [h.part a1.1.1.le A.le a2.1.2.le, h'.part b1.1.1.le B.le b2.1.2.le]
  -- the parameter of the first piece
  have hu : ∀ r ∈ Icc (0 : ℝ) 1, E s + (E T - E s) * r ∈ Icc (E s) (E T) := fun r hr => N47_2Fin.aff_mem A.le hr
  have hu' : ∀ r ∈ Icc (0 : ℝ) 1, E s + (E T - E s) * r ∈ Ioo (0 : ℝ) 1 := fun r hr => ⟨a1.1.1.trans_le (hu r hr).1, (hu r hr).2.trans_lt a2.1.2⟩
  have hφ : ∀ r ∈ Icc (0 : ℝ) 1, s ≤ φ (E s + (E T - E s) * r) ∧ φ (E s + (E T - E s) * r) ≤ T := fun r hr =>
    ⟨by have := h.clk.mono.monotoneOn a1.1 (hu' r hr) (hu r hr).1; rwa [a1.2] at this,
      by have := h.clk.mono.monotoneOn (hu' r hr) a2.1 (hu r hr).2; rwa [a2.2] at this⟩
  let m : ℝ → Ici s := fun r => ⟨max (φ (E s + (E T - E s) * r)) s, mem_Ici.2 (le_max_right _ _)⟩
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, (m r : ℝ) = φ (E s + (E T - E s) * r) := fun r hr => max_eq_left (hφ r hr).1
  have heT : ∀ r ∈ Icc (0 : ℝ) 1, (e (m r) : ℝ) ≤ T' := fun r hr => by
    rw [← he]; exact e.monotone (show (m r : ℝ) ≤ T by rw [hm r hr]; exact (hφ r hr).2)
  have hmJ : ∀ r ∈ Icc (0 : ℝ) 1, (e (m r) : ℝ) ∈ J := fun r hr => h'.down _ hT' _ (heT r hr)
  have hD : 0 < E' T' - E' t := by linarith
  let ψ : ℝ → ℝ := fun r => (E' (e (m r)) - E' t) / (E' T' - E' t)
  have hψ : ∀ r, E' t + (E' T' - E' t) * ψ r = E' (e (m r)) := fun r => by
    show _ + _ * (_ / _) = _
    rw [mul_div_cancel₀ _ hD.ne']; ring
  refine ofFun_reparam (φ := ψ) (h'.cont.comp (by fun_prop)).continuousOn ⟨fun r hr r' hr' hle => ?_, fun r hr => ?_, fun w hw => ?_⟩ fun r hr => ?_
  · refine div_le_div_of_nonneg_right (sub_le_sub_right (h'.clk.mono_E (hmJ r hr) (hmJ r' hr') (e.monotone (show (m r : ℝ) ≤ m r' from ?_))) _) hD.le
    rw [hm r hr, hm r' hr']
    exact h.clk.mono.monotoneOn (hu' r hr) (hu' r' hr') (by nlinarith)
  · exact ⟨div_nonneg (sub_nonneg.2 (h'.clk.mono_E ht (hmJ r hr) (e (m r)).2)) hD.le,
      (div_le_one hD).2 (sub_le_sub_right (h'.clk.mono_E (hmJ r hr) hT' (heT r hr)) _)⟩
  · set w' := E' t + (E' T' - E' t) * w with hw'
    have g1 : w' ∈ Icc (E' t) (E' T') := N47_2Fin.aff_mem B.le hw
    have g2 : w' ∈ Ioo (0 : ℝ) 1 := ⟨b1.1.1.trans_le g1.1, g1.2.trans_lt b2.1.2⟩
    have g3 : t ≤ φ' w' := by have := h'.clk.mono.monotoneOn b1.1 g2 g1.1; rwa [b1.2] at this
    have g4 : φ' w' ≤ T' := by have := h'.clk.mono.monotoneOn g2 b2.1 g1.2; rwa [b2.2] at this
    set r₀ := e.symm ⟨φ' w', g3⟩ with hr₀
    have g5 : (r₀ : ℝ) ≤ T := by
      have : r₀ ≤ ⟨T, hsT.le⟩ := by
        rw [← e.symm_apply_apply ⟨T, hsT.le⟩]
        exact e.symm.monotone (show φ' w' ≤ (e ⟨T, hsT.le⟩ : ℝ) by rw [he]; exact g4)
      exact this
    have g6 : (r₀ : ℝ) ∈ I := h.down _ hT _ g5
    have hA : 0 < E T - E s := by linarith
    have g7 : (E r₀ - E s) / (E T - E s) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 (h.clk.mono_E hs g6 r₀.2)) hA.le, (div_le_one hA).2 (sub_le_sub_right (h.clk.mono_E g6 hT g5) _)⟩
    refine ⟨_, g7, ?_⟩
    have g8 : m ((E r₀ - E s) / (E T - E s)) = r₀ := Subtype.ext (by
      rw [hm _ g7, mul_div_cancel₀ _ hA.ne', add_sub_cancel, (h.clk.back _ g6).2])
    show (E' (e (m _)) - E' t) / _ = w
    rw [g8, hr₀, e.apply_symm_apply]
    show (E' (φ' w') - E' t) / _ = w
    rw [h'.clk.inv g2, hw', add_sub_cancel_left, mul_div_cancel_left₀ _ hD.ne']
  · show whl v y q' φ' (E' t + (E' T' - E' t) * ψ r) = whl a x q φ (E s + (E T - E s) * r)
    have g1 := h'.clk.back _ (hmJ r hr)
    rw [hψ, whl_mid g1.1, g1.2, whl_mid (hu' r hr), hxy (m r) (by rw [hm r hr]; exact (hφ r hr).2), hm r hr]

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem part_lim (c : Curve) (p : ℝ) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 1)) : Tendsto (fun n => c.part p (u n)) atTop (𝓝 (c.part p 1)) := by
  have h1 : Tendsto (fun n => Curve.ofRaw (partOf c.rep p (u n))) atTop (𝓝 (Curve.ofRaw (partOf c.rep p 1))) :=
    (CurveBorel.continuous_ofRaw.tendsto _).comp ((continuous_partOf.tendsto (c.rep, p, (1 : ℝ))).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hu)))
  rw [part_eq_partOf]
  exact h1.congr fun n => (part_eq_partOf c p (u n)).symm

theorem Rd.late (h : Rd a x I c q φ E κ) {T : ℕ → ℝ} (hT : ∀ n, T n ∈ I) (hl : ∀ n : ℕ, φ (1 - 1 / ((n : ℝ) + 2)) < T n) :
    Tendsto (fun n => κ (E (T n))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => E (T n)) atTop (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => Ioo_subset_Icc_self (h.clk.back _ (hT n)).1⟩
    have h2 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun n => ?_) fun n => (h.clk.back _ (hT n)).1.2.le
    have h4 : (1 : ℝ) - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
      have h5 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      refine ⟨sub_pos.2 ((div_lt_one h5).2 (by linarith [n.cast_nonneg (α := ℝ)])), by linarith [one_div_pos.2 h5]⟩
    exact ((h.clk.lt_iff h4 (hT n)).1 (hl n)).le
  have h2 := (h.clo.cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h1
  rwa [h.clo.one] at h2

/-- **Paths which go on together have the same tail.** -/
theorem tail_eq (h : Rd a x I c q φ E κ) (h' : Rd v y J d q' φ' E' κ') {S : Set ℂ} {s t : ℝ} (hM : Mrg x y I J S a v s t) :
    c.part (κ (E s)) 1 = d.part (κ' (E' t)) 1 := by
  have hn : ∀ n : ℕ, (1 : ℝ) - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := fun n => by
    have h5 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨sub_pos.2 ((div_lt_one h5).2 (by linarith [n.cast_nonneg (α := ℝ)])), by linarith [one_div_pos.2 h5]⟩
  have hmax : ∀ {L : Set ℝ} {p r : ℝ}, p ∈ L → r ∈ L → max p r ∈ L := fun {L p r} hp hr => by
    rcases max_choice p r with e | e <;> rw [e] <;> assumption
  choose T hT T' hT' h1 h2 e h3 h4 h5 using fun n : ℕ => hM.far _ (hmax (h.clk.maps (hn n)) hM.hs) _ (hmax (h'.clk.maps (hn n)) hM.ht)
  have l1 := h.late hT fun n => (le_max_left _ _).trans_lt (h1 n)
  have l2 := h'.late hT' fun n => (le_max_left _ _).trans_lt (h2 n)
  refine tendsto_nhds_unique (part_lim c _ l1) ((part_lim d _ l2).congr fun n => ?_)
  exact (mid h h' hM.hs hM.ht (hT n) (hT' n) ((le_max_right _ _).trans_lt (h1 n)) ((le_max_right _ _).trans_lt (h2 n)) (e n) (h4 n) (h5 n)).symm

end Tail

end IGBlueprint.Lib.N50_2Fin.TailE
