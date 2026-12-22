import IGBlueprint.Lib.N7_3PieceCount
import IGBlueprint.Lib.N10_7Count

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

/-! The exposed boundary data of the first walk of node 10.7 jumps at boundedly
many points. -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass IGBlueprint.Lib.N7_3PieceCount IGBlueprint.Lib.N7_2Algebra

local notation "QH" => QuantumZipper.H

set_option maxHeartbeats 3200000 in
/-- At most `N` pieces give at most `N` breakpoints of the exposed data. -/
theorem breaks_of_pieces_termArc {p : TermArc} {N : ℕ}
    (hq : p.retained.ofChord p.arc) (hsimp : p.arc.Simple)
    (hbank : bank p.retained.chart p.side = p.arc.openTrace)
    (h0 : p.retained.chart (pt 0) = p.arc.run 0)
    (h1 : p.retained.chart pole = p.arc.run 1)
    (hfin : Pieces p.side p.data p.arc N) :
    ∃ (n : ℕ) (b : Fin n → ℝ) (v : Fin (n + 1) → ℝ),
      n ≤ N ∧ StrictMono b ∧ (∀ i, 0 < b i) ∧
      (∀ r ∈ Ioo (0 : ℝ) (if h : 0 < n then b ⟨0, h⟩ else r + 1), p.exposed r = v 0) ∧
      (∀ i : Fin n, ∀ r : ℝ, b i < r → (∀ j : Fin n, i < j → r < b j) → p.exposed r = v i.succ) := by
  obtain ⟨m, hmN, τ, hτm, hτ0, hτ1, hpieces⟩ := hfin
  -- Define `θ : ℝ → ℝ` on `(0, ∞)` as `θ r := p.arc.firstTime {p.retained.chart (realPt (p.side.sign * r))}`!
  let θ : ℝ → ℝ := fun r => p.arc.firstTime {p.retained.chart (realPt (p.side.sign * r))}
  -- `θ` is continuous, strictly increasing, and maps `(0, ∞)` bijectively onto `(0, 1)`!
  have hθ_mem : ∀ r > 0, θ r ∈ Ioo (0 : ℝ) 1 ∧ p.arc.run (θ r) = p.retained.chart (realPt (p.side.sign * r)) := by
    intro r hr
    have hsr : p.side.sign * r ∈ p.side.ray := by
      show 0 < p.side.sign * (p.side.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr
    have hmem : p.retained.chart (realPt (p.side.sign * r)) ∈ p.arc.openTrace :=
      hbank ▸ ⟨realPt (p.side.sign * r), ⟨p.side.sign * r, hsr, rfl⟩, rfl⟩
    obtain ⟨t, ht, htr⟩ := hmem
    have hft : θ r = t := by
      obtain ⟨hu, he⟩ := N17_2Step.firstTime_spec (show p.retained.chart (realPt (p.side.sign * r)) ∈ p.arc.trace from
        ⟨t, ⟨ht.1.le, ht.2.le⟩, htr⟩)
      exact hsimp hu ⟨ht.1.le, ht.2.le⟩ (he.trans htr.symm)
    exact ⟨hft ▸ ht, hft ▸ htr⟩
  have hθ_bij : BijOn θ (Ioi (0 : ℝ)) (Ioo (0 : ℝ) 1) := by
    refine ⟨fun r hr => (hθ_mem r hr).1, ?_, ?_⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1' := (hθ_mem r₁ hr₁).2
      have h2' := (hθ_mem r₂ hr₂).2
      rw [heq] at h1'
      have hinj := hq.2.2.2.2.1.2 (N4_5J.realPt_mem_closure _) (N4_5J.realPt_mem_closure _) (h1'.symm.trans h2')
      have hreal := Complex.ofReal_injective (OnePoint.coe_injective hinj)
      have hmul := congrArg (fun x => p.side.sign * x) hreal
      simpa only [← mul_assoc, Side.sign_sq, one_mul] using hmul
    · intro t ht
      have hmem : p.arc.run t ∈ bank p.retained.chart p.side := hbank.symm ▸ ⟨t, ht, rfl⟩
      obtain ⟨_, ⟨x, hxray, rfl⟩, hxt⟩ := hmem
      set r := p.side.sign * x
      have hrpos : 0 < r := hxray
      have hxr : p.side.sign * r = x := by simp only [r, ← mul_assoc, Side.sign_sq, one_mul]
      refine ⟨r, hrpos, ?_⟩
      have htr := (hθ_mem r hrpos).2
      rw [hxr] at htr
      exact hsimp ⟨(hθ_mem r hrpos).1.1.le, (hθ_mem r hrpos).1.2.le⟩ ⟨ht.1.le, ht.2.le⟩ (htr.trans hxt)
  -- `θ` is continuous on `Ioi 0` (since `p.arc.run` is a homeomorphism `Icc 0 1 ≃ₜ p.arc.trace`!),
  -- hence strictly monotone on `Ioi 0`; since `θ(r) → 0` as `r ↓ 0`, `θ` is STRICTLY INCREASING on `Ioi 0`!
  have hθ_cont : ContinuousOn θ (Ioi (0 : ℝ)) := by
    -- `p.arc.run` is a continuous bijection from compact `Icc 0 1` to Hausdorff `p.arc.trace`, so its inverse is continuous!
    intro r hr
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let K_out : Set ℝ := Icc (0 : ℝ) 1 \ Metric.ball (θ r) ε
    have hK_comp : IsCompact K_out := isCompact_Icc.diff Metric.isOpen_ball
    have hImg_cl : IsClosed (p.arc.run '' K_out) :=
      (hK_comp.image_of_continuousOn (N17_2Window.continuous_run p.arc).continuousOn).isClosed
    have hnot : p.retained.chart (realPt (p.side.sign * r)) ∉ p.arc.run '' K_out := by
      rintro ⟨u, huK, hur⟩
      have heq := hsimp huK.1 ⟨(hθ_mem r hr).1.1.le, (hθ_mem r hr).1.2.le⟩ (hur.trans (hθ_mem r hr).2.symm)
      rw [heq] at huK; exact huK.2 (Metric.mem_ball_self hε)
    have hchart_cont : ContinuousOn (fun a : ℝ => p.retained.chart (realPt (p.side.sign * a))) (Ioi (0 : ℝ)) :=
      hq.2.2.2.2.1.1.1.2.comp (N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousOn
        fun a _ => N4_5J.realPt_mem_closure _
    have hpre := (hchart_cont r hr).preimage_mem_nhdsWithin (hImg_cl.isOpen_compl.mem_nhds hnot)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
    refine ⟨δ, hδ, fun a ha0 had => ?_⟩
    have hnot_in := hball ⟨had, ha0⟩
    by_contra hge
    exact hnot_in ⟨θ a, ⟨⟨(hθ_mem a ha0).1.1.le, (hθ_mem a ha0).1.2.le⟩, hge⟩, (hθ_mem a ha0).2⟩
  have hθ_mono : StrictMonoOn θ (Ioi (0 : ℝ)) := by
    -- Continuous injective on convex `Ioi 0` is strictly monotone; since `θ(r) → 0` as `r ↓ 0` (from `h0`), it is strictly increasing!
    have hinc_or_dec : StrictMonoOn θ (Ioi (0 : ℝ)) ∨ StrictAntiOn θ (Ioi (0 : ℝ)) := by
      have hloc : ∀ b : ℝ, 0 < b → StrictMonoOn θ (Ioo 0 b) ∨ StrictAntiOn θ (Ioo 0 b) := fun b hb =>
        (hθ_cont.mono Ioo_subset_Ioi_self).strictMonoOn_of_injOn_Ioo hb (hθ_bij.injOn.mono Ioo_subset_Ioi_self)
      rcases hloc 2 (by norm_num) with hinc2 | hdec2
      · left; intro x hx y hy hxy
        rcases hloc (max y 2 + 1) (by positivity) with hinc' | hdec'
        · exact hinc' ⟨hx, by linarith [le_max_left y 2]⟩ ⟨hy, by linarith [le_max_left y 2]⟩ hxy
        · exfalso
          have h1 := hinc2 (show (1 / 2 : ℝ) ∈ Ioo 0 2 by norm_num) (show (1 : ℝ) ∈ Ioo 0 2 by norm_num) (by norm_num)
          have h2 := hdec' (show (1 / 2 : ℝ) ∈ Ioo 0 (max y 2 + 1) by constructor <;> linarith [le_max_right y 2])
            (show (1 : ℝ) ∈ Ioo 0 (max y 2 + 1) by constructor <;> linarith [le_max_right y 2]) (by norm_num)
          linarith
      · right; intro x hx y hy hxy
        rcases hloc (max y 2 + 1) (by positivity) with hinc' | hdec'
        · exfalso
          have h1 := hdec2 (show (1 / 2 : ℝ) ∈ Ioo 0 2 by norm_num) (show (1 : ℝ) ∈ Ioo 0 2 by norm_num) (by norm_num)
          have h2 := hinc' (show (1 / 2 : ℝ) ∈ Ioo 0 (max y 2 + 1) by constructor <;> linarith [le_max_right y 2])
            (show (1 : ℝ) ∈ Ioo 0 (max y 2 + 1) by constructor <;> linarith [le_max_right y 2]) (by norm_num)
          linarith
        · exact hdec' ⟨hx, by linarith [le_max_left y 2]⟩ ⟨hy, by linarith [le_max_left y 2]⟩ hxy
    rcases hinc_or_dec with hinc | hdec
    · exact hinc
    · exfalso
      -- If `θ` were strictly decreasing, `θ(r) → 1` as `r ↓ 0`, contradicting `p.retained.chart (pt 0) = p.arc.run 0`!
      have hlim_chart : Tendsto (fun n : ℕ => p.retained.chart (realPt (p.side.sign / ((n : ℝ) + 1)))) atTop (𝓝 (p.arc.run 0)) := by
        rw [← h0]
        have h1 : Tendsto (fun n : ℕ => realPt (p.side.sign / ((n : ℝ) + 1))) atTop (𝓝[closure half] (pt 0)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => N4_5J.realPt_mem_closure _⟩
          have ht : Tendsto (fun n : ℕ => p.side.sign / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            (tendsto_const_div_atTop_nhds_zero_nat p.side.sign).comp (tendsto_add_atTop_nat 1) |>.congr fun n => by simp
          simpa [realPt, pt, Function.comp_def, Complex.ofReal_div] using (N7_3Pocket.continuous_realPt.tendsto 0).comp ht
        exact (hq.2.2.2.2.1.1.1.2 (pt 0) (N4_5J.realPt_mem_closure 0)).tendsto.comp h1
      -- On the other hand, `θ (1 / (n + 1)) ≥ θ 1 > 0` for all `n`!
      have hge1 : ∀ n : ℕ, θ 1 ≤ θ (((n : ℝ) + 1)⁻¹) := fun n => by
        rcases eq_or_lt_of_le (show ((n : ℝ) + 1)⁻¹ ≤ 1 by exact inv_le_one_of_one_le₀ (by linarith)) with heq | hlt
        · rw [heq]
        · exact (hdec (show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity) (show (0 : ℝ) < 1 by norm_num) hlt).le
      have hcl : p.arc.run 0 ∈ p.arc.run '' Icc (θ 1) 1 := by
        have hc_img : IsClosed (p.arc.run '' Icc (θ 1) 1) :=
          (isCompact_Icc.image_of_continuousOn (N17_2Window.continuous_run p.arc).continuousOn).isClosed
        refine hc_img.mem_of_tendsto hlim_chart (Eventually.of_forall fun n => ?_)
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
        have hrew : p.side.sign / ((n : ℝ) + 1) = p.side.sign * ((n : ℝ) + 1)⁻¹ := div_eq_mul_inv _ _
        rw [hrew, ← (hθ_mem _ hpos).2]
        exact ⟨θ (((n : ℝ) + 1)⁻¹), ⟨hge1 n, (hθ_mem _ hpos).1.2.le⟩, rfl⟩
      obtain ⟨u, hu, hu0⟩ := hcl
      have heq := hsimp ⟨le_rfl, zero_le_one⟩ ⟨(hθ_mem 1 one_pos).1.1.le.trans hu.1, hu.2⟩ hu0.symm
      linarith [(hθ_mem 1 one_pos).1.1, hu.1]
  -- Now pull back the `m - 1` interior breakpoints `τ 1, ..., τ (m - 1) ∈ Ioo 0 1`!
  cases hm : m with
  | zero =>
    exfalso; have h0l : (0 : Fin (m + 1)) = Fin.last m := by ext; simp [hm]
    have := hτ0.symm.trans (h0l ▸ hτ1); norm_num at this
  | succ n =>
    subst hm
    have hex_b : ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧ θ r = τ ⟨i.1 + 1, by omega⟩ := fun i => by
      have hmem : τ ⟨i.1 + 1, by omega⟩ ∈ Ioo (0 : ℝ) 1 :=
        ⟨hτ0 ▸ hτm (show (0 : Fin (n + 2)) < ⟨i.1 + 1, by omega⟩ from Nat.succ_pos _),
         hτ1 ▸ hτm (show (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) < Fin.last (n + 1) from by show i.1 + 1 < n + 1; omega)⟩
      obtain ⟨r, hr, hθr⟩ := hθ_bij.surjOn hmem
      exact ⟨r, hr, hθr⟩
    choose b hbpos hbθ using hex_b
    have hbm : StrictMono b := fun i j hij => by
      by_contra hle; push_neg at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have h1 := (hbθ i).symm.trans (heq ▸ hbθ j)
        exact (hτm (show (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) < ⟨j.1 + 1, by omega⟩ from Nat.succ_lt_succ hij)).ne h1
      · have h1 := hθ_mono (hbpos j) (hbpos i) hlt
        rw [hbθ j, hbθ i] at h1
        exact not_lt.2 h1.le (hτm (show (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) < ⟨j.1 + 1, by omega⟩ from Nat.succ_lt_succ hij))
    -- Pick the constant value `v i` on each piece `i : Fin (n + 1)` (`0` on active pieces, `v_conn` on connector pieces)!
    let v : Fin (n + 1) → ℝ := fun i =>
      if h : ∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, p.arc.run r ∈ p.side.physicalRay then 0
      else ((hpieces i).resolve_left h ((τ i.castSucc + τ i.succ) / 2)
        ⟨by linarith [hτm (show i.castSucc < i.succ from Nat.lt_succ_self i.1)],
         by linarith [hτm (show i.castSucc < i.succ from Nat.lt_succ_self i.1)]⟩).2.choose
    have hpiece_val : ∀ (i : Fin (n + 1)) (r : ℝ), 0 < r →
        θ r ∈ Ioo (τ i.castSucc) (τ i.succ) → p.exposed r = v i := by
      intro i r hr hθI
      dsimp only [v]
      split_ifs with hact
      · unfold TermArc.exposed
        have hnot_orig : ¬ p.original r := fun horig => by
          have hsr : p.side.sign * r ∈ p.side.ray := by
            show 0 < p.side.sign * (p.side.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr
          have hnbhd := eventually_run_mem_of_original hq hsimp hbank hsr (hθ_mem r hr).1 (hθ_mem r hr).2 horig
          exact hact (θ r) hθI hnbhd
        rw [if_neg hnot_orig]
      · have hconn := (hpieces i).resolve_left hact
        have horig : p.original r := by
          -- On the open interval `θ⁻¹ (Ioo (τ i.castSucc) (τ i.succ))` around `r`, `p.retained.chart (realPt (s.sign * a)) = p.arc.run (θ a) ∈ s.physicalRay`!
          have hpre := (hθ_cont r hr).preimage_mem_nhdsWithin (isOpen_Ioo.mem_nhds hθI)
          rw [nhdsWithin_eq_nhds.2 (isOpen_Ioi.mem_nhds hr)] at hpre
          filter_upwards [hpre, isOpen_Ioi.mem_nhds hr] with a haI ha0
          rw [← (hθ_mem a ha0).2]
          exact (hconn (θ a) haI).1
        unfold TermArc.exposed; rw [if_pos horig]
        have hval_spec := (hconn ((τ i.castSucc + τ i.succ) / 2)
          ⟨by linarith [hτm (show i.castSucc < i.succ from Nat.lt_succ_self i.1)],
           by linarith [hτm (show i.castSucc < i.succ from Nat.lt_succ_self i.1)]⟩).2.choose_spec
        have heq := hval_spec.2 (θ r) hθI
        rwa [(hθ_mem r hr).2] at heq
    refine ⟨n, b, v, by omega, hbm, hbpos, ?_, ?_⟩
    · intro r hr
      refine hpiece_val 0 r hr.1 ⟨?_, ?_⟩
      · rw [show τ (0 : Fin (n + 1)).castSucc = 0 from hτ0]; exact (hθ_mem r hr.1).1.1
      · split_ifs at hr with hn
        · have h := (hbθ ⟨0, hn⟩).symm
          have hfin : (0 : Fin (n + 1)).succ = ⟨(⟨0, hn⟩ : Fin n).1 + 1, by omega⟩ := rfl
          rw [hfin, h]; exact hθ_mono hr.1 (hbpos ⟨0, hn⟩) hr.2
        · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
          have hlast : (0 : Fin (n + 1)).succ = Fin.last (n + 1) := by ext; simp [hn0]
          have hsucc : τ (0 : Fin (n + 1)).succ = 1 := by rw [hlast, hτ1]
          change θ r < τ (0 : Fin (n + 1)).succ
          rw [hsucc]; exact (hθ_mem r hr.1).1.2
    · intro i r hbir hgt
      have hrpos : 0 < r := (hbpos i).trans hbir
      refine hpiece_val i.succ r hrpos ⟨?_, ?_⟩
      · rw [show τ i.succ.castSucc = θ (b i) from (hbθ i).symm]
        exact hθ_mono (hbpos i) hrpos hbir
      · by_cases hnext : i.1 + 1 < n
        · rw [show τ i.succ.succ = θ (b ⟨i.1 + 1, hnext⟩) from (hbθ ⟨i.1 + 1, hnext⟩).symm]
          exact hθ_mono hrpos (hbpos ⟨i.1 + 1, hnext⟩) (hgt ⟨i.1 + 1, hnext⟩ (Nat.lt_succ_self i.1))
        · have hlast : i.succ.succ = Fin.last (n + 1) := by ext; simp; omega
          rw [hlast, hτ1]; exact (hθ_mem r hrpos).1.2

/-- A finished pass whose curve has at most `N` pieces exposes data that is
locally constant off at most `N` points. -/
theorem exposed_jumps_of_pieces {k : ℝ} {p : Pass} (hterm : p.terminates)
    (hgeom : CursorGeom k p.side p.data p.field (p.cursor p.length)) {N : ℕ}
    (hN : Pieces p.side p.data p.arc N) :
    ∃ F : Finset ℝ, F.card ≤ N ∧ ∀ r > 0, r ∉ F → ∀ᶠ a in 𝓝 r, p.exposed a = p.exposed r := by
  have hdone : (p.cursor p.length).done = true := Nat.sInf_mem hterm
  have hpc := hgeom.piece
  have hfin : p.arc.finish = pole := by
    have h := hgeom.finish_eq; rwa [hdone, if_pos rfl] at h
  have hpc_simp : p.arc.Simple :=
    hpc.simple.resolve_left fun hconst => by
      have h0 : p.arc.finish = pt 0 := by
        change (p.cursor p.length).past.finish = pt 0; rw [hconst]
        simp [Curve.finish, N7_3Base.curve_const_run]
      exact OnePoint.coe_ne_infty 0 (h0.symm.trans hfin)
  have hchord : halfChord p.arc := ⟨hpc.start_eq, hfin, hpc.in_cl⟩
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hpc_simp hchord hpc.disj_opp
  obtain ⟨n, b, v, hnN, hbm, _, h0, hmid⟩ :=
    breaks_of_pieces_termArc (p := p.toTermArc) (N := N) hfp.2.1 hpc_simp
      (by
          have h1 := hfp.2.1.2.2.2.2.2.2.2.1
          have hside : (incident p.arc p.side.opp.sign).side = p.side.opp := hfp.2.2.1
          have h0' : (incident p.arc p.side.opp.sign).first = 0 := hfp.2.2.2.2.1
          have h1' : (incident p.arc p.side.opp.sign).last = 1 := hfp.2.2.2.2.2.1
          have hpart : p.arc.part 0 1 = p.arc := by
            unfold Curve.part
            simp only [sub_zero, one_mul, zero_add]
            exact N1_2.ofFun_run (N4_3Rep.hasRep p.arc)
          change bank (incident p.arc p.side.opp.sign).chart p.side = p.arc.openTrace
          have h1_rw := h1; rw [hside, Side.opp_opp] at h1_rw
          simpa only [Pocket.arc, h0', h1', hpart] using h1_rw)
      (by
          have h0' : (incident p.arc p.side.opp.sign).first = 0 := hfp.2.2.2.2.1
          have := hfp.2.1.2.2.2.2.1.1.2.1; rwa [h0'] at this)
      (by
          have h1' : (incident p.arc p.side.opp.sign).last = 1 := hfp.2.2.2.2.2.1
          have := hfp.2.1.2.2.2.2.1.1.2.2; rwa [h1'] at this)
      hN
  refine ⟨Finset.univ.image b, Finset.card_image_le.trans (by simpa using hnN), fun r hr hrF => ?_⟩
  have hne : ∀ i, b i ≠ r := fun i h => hrF (Finset.mem_image.2 ⟨i, Finset.mem_univ i, h⟩)
  change ∀ᶠ a in 𝓝 r, p.toTermArc.exposed a = p.toTermArc.exposed r
  by_cases hS : (Finset.univ.filter fun i => b i < r).Nonempty
  · obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i => b i < r).exists_max_image id hS
    have hbi : b i < r := (Finset.mem_filter.1 hi).2
    have hgt : ∀ j, i < j → r < b j := fun j hj => by
      rcases lt_or_gt_of_ne (hne j) with h | h
      · exact absurd (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)) (not_le.2 hj)
      · exact h
    have hnear : ∀ᶠ a in 𝓝 r, ∀ j, i < j → a < b j := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : i < j
      · exact (eventually_lt_nhds (hgt j hj)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hj h).elim
    filter_upwards [eventually_gt_nhds hbi, hnear] with a ha ha'
    rw [hmid i a ha ha', hmid i r hbi hgt]
  · have hgt : ∀ j, r < b j := fun j => by
      rcases lt_or_gt_of_ne (hne j) with h | h
      · exact (hS ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩⟩).elim
      · exact h
    have hnear : ∀ᶠ a in 𝓝 r, 0 < a ∧ a < (if h : 0 < n then b ⟨0, h⟩ else a + 1) := by
      by_cases hn : 0 < n
      · simp only [dif_pos hn]
        exact (eventually_gt_nhds hr).and (eventually_lt_nhds (hgt ⟨0, hn⟩))
      · simp only [dif_neg hn]
        exact (eventually_gt_nhds hr).mono fun a ha => ⟨ha, lt_add_one a⟩
    have hself := hnear.self_of_nhds
    filter_upwards [hnear] with a ha
    have h1 : p.toTermArc.exposed a = v 0 := by
      by_cases hn : 0 < n
      · simp only [dif_pos hn] at ha h0
        exact h0 a ⟨ha.1, ha.2⟩
      · simp only [dif_neg hn] at h0
        exact h0 a ⟨ha.1, lt_add_one a⟩
    have h2 : p.toTermArc.exposed r = v 0 := by
      by_cases hn : 0 < n
      · simp only [dif_pos hn] at hself h0
        exact h0 r ⟨hself.1, hself.2⟩
      · simp only [dif_neg hn] at h0
        exact h0 r ⟨hr, lt_add_one r⟩
    rw [h1, h2]

/-- The constant curve has one piece. -/
theorem pieces_const (s : Side) (u : Wall) : Pieces s u (.const (pt 0)) 1 := by
  refine ⟨1, le_rfl, ![0, 1], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl,
    fun i => Or.inl fun t _ h => ?_⟩
  have h0 := h.self_of_nhds
  rw [N7_3Base.curve_const_run] at h0
  obtain ⟨a, ha, hae⟩ := h0
  have ha0 : a = 0 := Complex.ofReal_eq_zero.1 (OnePoint.coe_injective hae)
  subst ha0
  change 0 < s.sign * 0 at ha
  simp at ha

/-- The finished curve of a walk has at most one piece more than the wall has
jumps, plus one. -/
theorem walk_pieces {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hfresh : Pass.fresh P k prior F) (hvalid : ∀ᵐ ω ∂P, (F ω).data.valid)
    (hterm : ∀ᵐ ω ∂P, (F ω).terminates) :
    ∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor (F ω).length) ∧
      Pieces s (F ω).data (F ω).arc ((F ω).data.steps.length + 2) := by
  have hend : AEMeasurable (fun ω => (F ω).endHistory) P :=
    (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh.2.1
  have hdone : ∀ n, AEMeasurable (fun ω => ((F ω).cursor n).done) P := fun n => by
    have hm : Measurable fun e : ℕ → Curve × Word × Bool × (Sph → Sph) => (e n).2.2.1 := by
      fun_prop
    exact hm.comp_aemeasurable hend
  have hmain : ∀ n : ℕ, ∀ᵐ ω ∂P,
      (∀ j ≤ n, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor j) ∧
        Pieces s (F ω).data ((F ω).cursor j).past (j + 1)) ∧
      (((F ω).cursor n).done = false →
        sepSiteCount s ((F ω).cursor n).w + n ≤ (F ω).data.steps.length) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hvalid] with ω hv
      have h0 : (F ω).cursor 0 = Cursor.beginPass k s (F ω).data (F ω).field := by
        simp [Pass.cursor, hFk ω, hFs ω]
      refine ⟨fun j hj => ?_, fun _ => ?_⟩
      · rw [Nat.eq_zero_of_le_zero hj, h0]
        exact ⟨cursorGeom_beginPass hk s hv (F ω).field, pieces_const s _⟩
      · rw [Nat.add_zero, h0]
        exact sepSiteCount_passWord_le k s (F ω).data
    | succ n ih =>
      have hstep := ae_step_geom_and_count (P := P) (X := X) (prior := prior) hk s F hFk hFs n
        (hfresh.1 n) (ih.mono fun _ hh => (hh.1 n le_rfl).1) (ih.mono fun _ hh => hh.2) (hdone n)
      filter_upwards [ih, hstep] with ω hh hs
      refine ⟨fun j hj => ?_, hs.2.1⟩
      rcases Nat.le_succ_iff.1 hj with hle | rfl
      · exact hh.1 j hle
      refine ⟨hs.1, ?_⟩
      obtain ⟨hg, hp⟩ := hh.1 n le_rfl
      have hcur : (F ω).cursor (n + 1) = ((F ω).cursor n).step k s := by
        simp only [Pass.cursor, Function.iterate_succ_apply', hFk ω, hFs ω]
      rw [Nat.succ_eq_add_one, hcur]
      unfold Cursor.step
      split_ifs with hd hr
      · exact hp.mono (Nat.le_succ _)
      · have hd' : ((F ω).cursor n).done = false := by simpa using hd
        have r := hs.2.2 hd' hr
        exact pieces_activeStep hk hg hd' hr
          ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1⟩ hp
      · exact pieces_connect hk hg (by simpa using hd) hr hp
  filter_upwards [ae_all_iff.2 hmain, walk_length_le hk s F hFk hFs hfresh hvalid, hterm]
    with ω hh hlen _
  have h := (hh (F ω).length).1 (F ω).length le_rfl
  exact ⟨h.1, h.2.mono (by omega)⟩

/-- The data exposed by the first walk jumps at boundedly many points. -/
theorem upPass_exposed_jumps {k : ℝ} (hk : ordinary k) (s : Side) {v : Wall} (hv : v.valid) :
    ∀ᵐ h ∂(passWord k s v).field k, ∃ F : Finset ℝ, F.card ≤ v.steps.length + 2 ∧
      ∀ r > 0, r ∉ F → ∀ᶠ a in 𝓝 r, (upPass k s v h).exposed a = (upPass k s v h).exposed r := by
  obtain ⟨_, hP, hgood, hfresh, _⟩ := IGBlueprint.Lib.N7_3.n7_3_strict k s v hk hv
  have := hP
  have hterm : ∀ᵐ h ∂(passWord k s v).field k, (upPass k s v h).terminates :=
    hgood.mono fun _ hh => hh.1.1
  filter_upwards [hterm, walk_pieces hk s (upPass k s v) (fun _ => rfl) (fun _ => rfl) hfresh
    (Eventually.of_forall fun _ => hv) hterm] with h ht hp
  exact exposed_jumps_of_pieces ht hp.1 hp.2

/-- The second walk has boundedly many steps. -/
theorem downPass_length_le_steps {k : ℝ} (hk : ordinary k) (s : Side) {v : Wall} (hv : v.valid) :
    ∀ᵐ h ∂(passWord k s v).field k, (upPass k s v h).down.length ≤ v.steps.length + 3 :=
  downPass_length_le_of_exposed hk s hv (v.steps.length + 2) (upPass_exposed_jumps hk s hv)

/-- Every step used by either walk has index below a number depending only on
the original wall. This is the `m` of `shape107`. -/
theorem used_index_lt {k : ℝ} (hk : ordinary k) {s : Side} {e : End} {u : Wall}
    {r : SideRun} {d : ℝ} (h : Input107 k s e u r d) :
    ∀ᵐ x ∂r.law, ∀ i : Leg, r.used x i → i.2 < u.steps.length + 3 := by
  have hk' : ordinary r.k := h.1.symm ▸ hk
  have hlen : (r.u.inSide r.disk).steps.length = u.steps.length := by
    have h1 := congrArg List.length h.2.2.2.2.1
    simpa [Wall.inSide] using h1
  filter_upwards [upPass_length_le hk' r.s (input_wall_valid h),
    downPass_length_le_steps hk' r.s (input_wall_valid h)] with x hup hdown i hi
  have hi' : i.2 < (r.pass x i).length := hi
  unfold SideRun.pass at hi'
  split_ifs at hi' with hb
  · change i.2 < (upPass r.k r.s (r.u.inSide r.disk) x).down.length at hi'
    omega
  · change i.2 < (upPass r.k r.s (r.u.inSide r.disk) x).length at hi'
    omega

end IGBlueprint.Lib.N10_7
