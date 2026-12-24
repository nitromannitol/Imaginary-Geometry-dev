import IGBlueprint.Lib.N78_MyhSid

/-!
# Node 78.1, `MoveSideStep`: the height at the side of the moving path in one chamber

`side_lim`: let `f` be a chart of the side `e` of the moving path `B` with its half disk in the chamber `D`, and let a run trace the piece of `B` in `D`. Then the mean of the
run in the chart, with the turn of the chart, has at the path the height of the side `e` of a flow line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mvp
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (inv inv_spec inv_diff)
open IGBlueprint.Lib.N79_1Rul (Fits)
open IGBlueprint.Lib.N79_1Rul.Rai (Bank Fit half_mono)
open IGBlueprint.Lib.N27_6Fin (mem_clHalf clHalf_sub)
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N78_Myf (plc plc_facts real_cl)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {r : ℝ} {f : ℂ → ℂ} {e : Side}

theorem side_lim {k : ℝ} (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hb : N78_Mue.NoBank B) (Bk : Bank I B e 0 1 r f)
    {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ} (Ft : Fit I B e r f T a) (hD : D ∈ I.disks A second) (hU : ∀ z ∈ halfDisk r, pt (f z) ∈ D.U)
    (hoff : ∀ z ∈ halfDisk r, pt (f z) ∉ B.trace) {T' : ℂ → ℂ → ℝ} {τ : ℂ → ℝ} (hF : Fits I A second D T' τ) (hW : N79_1Rul.Walls I A second D τ)
    {v : Word} (hv : v.ordered) {st : Stage} (hst : IsRunOf v (cellPiece I D B) st) :
    Tendsto (fun z => flowMean k v (cellPiece I D B) (inv D.chart (f z)) + chi k * τ (inv D.chart (f z)) - chi k * a z) (𝓝[H] (0 : ℂ))
      (𝓝 (e.select (-lam k) (lam k))) := by
  obtain ⟨α, β, St⟩ := exists_stay hI o hD
  obtain ⟨tc, fx, tm, ins⟩ := tme_facts hI o hb Bk hD hU St
  obtain ⟨r₁, r0, r1, fin⟩ := place_fin hD hI o hb Bk hU St
  obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, _, Se⟩ := N78_Mhd.exists_seat hI o
  obtain ⟨y', Q⟩ := Se.arm
  obtain ⟨hr, fc, fi, fd, -, -, -⟩ := Bk
  obtain ⟨p1, p2, p3⟩ := plc_facts hD.2.1 fc fi hU
  have hM := hD.2.1
  have hB := move_simple o
  have cs := (N78_Myi.cell_all hI o hD).1
  have hR := reg_of_run hst cs
  have hl := N78_Mub.life_pos hst cs
  have hpath : st.path = cellPiece I D B := hst.2.2.2
  have En := env_of_run (k := k) hst cs hv
  have hCh := N78_Mub.cham_chart hD
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := stay_clock hB hM St
  -- the reading of the side in the half plane
  set ψ : ℂ → ℂ := fun z => value (plc D f z) with hψ
  have cs1 : closure (halfDisk r₁) ⊆ closure (halfDisk r) := closure_mono (half_mono r1.le)
  have is1 : Icc (-r₁) r₁ ⊆ Ioo (-r) r := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have pv : ∀ z ∈ closure (halfDisk r₁), plc D f z = pt (ψ z) := fun z hz => by
    obtain ⟨w, hw⟩ := N79_1RulHld.exists_pt (fin z hz)
    simp only [hψ]; rw [hw]; rfl
  have rd : ∀ z ∈ closure (halfDisk r₁), D.chart (pt (ψ z)) = pt (f z) := fun z hz => by rw [← pv z hz]; exact (p1 z (cs1 hz)).2
  have ψcl : ∀ z ∈ closure (halfDisk r₁), ψ z ∈ closure H := fun z hz => N79_1RulHld.closure_pt.1 (by
    rw [← pv z hz]; exact (p1 z (cs1 hz)).1)
  have ψi : ∀ z ∈ halfDisk r₁, inv D.chart (f z) = ψ z ∧ ψ z ∈ H := fun z hz => by
    obtain ⟨h1, h2⟩ := N78_Mub.coord_eq hD (hU z (half_mono r1.le hz))
    have h3 : ψ z = inv D.chart (f z) := pt_emb.injective ((pv z (subset_closure hz)).symm.trans h2)
    exact ⟨h3.symm, h3 ▸ h1⟩
  have ψc : ContinuousOn ψ (closure (halfDisk r₁)) := fun z hz => by
    refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ ((p2 z (cs1 hz)).mono cs1)
    rw [pv z hz]; exact N74_1Full.continuousAt_value' _
  have ψj : InjOn ψ (closure (halfDisk r₁)) := fun z hz w hw h => p3 (cs1 hz) (cs1 hw) (by rw [pv z hz, pv w hw]; exact congrArg pt h)
  have ψd : DifferentiableOn ℂ ψ (halfDisk r₁) := by
    have h1 : DifferentiableOn ℂ (fun z => inv D.chart (f z)) (halfDisk r₁) :=
      (inv_diff hCh).comp (fd.mono (half_mono r1.le)) fun z hz => hU z (half_mono r1.le hz)
    exact h1.congr fun z hz => (ψi z hz).1.symm
  have sub2 : ∀ {r₂ : ℝ}, r₂ ≤ r₁ → closure (halfDisk r₂) ⊆ closure (halfDisk r₁) := fun h => closure_mono (half_mono h)
  -- the capacity times
  have hrun : ∀ x ∈ Ioo (-r₁) r₁, κ (tme B f x) ∈ Icc (0 : ℝ) 1 ∧ pt (ψ x) = st.path.run (κ (tme B f x)) := fun x hx => by
    have hx' := is1 (Ioo_subset_Icc_self hx)
    have h1 := Ioo_subset_Icc_self (ins x hx')
    refine ⟨k3 h1, ?_⟩
    rw [hpath, k5 _ h1, ← (fx x (Ioo_subset_Icc_self hx')).2.2, ← pv _ (real_cl r0 (Ioo_subset_Icc_self hx))]; rfl
  have hc : ContinuousOn (fun x => κ (tme B f x)) (Ioo (-r₁) r₁) := k2.comp (tc.mono fun x hx => Ioo_subset_Icc_self (is1 (Ioo_subset_Icc_self hx)))
    fun x hx => Ioo_subset_Icc_self (ins x (is1 (Ioo_subset_Icc_self hx)))
  obtain ⟨θ, hθ, hθm⟩ : ∃ θ, Tme st ψ θ (-r₁) r₁ ∧ e.select (StrictMonoOn θ (Ioo (-r₁) r₁)) (StrictAntiOn θ (Ioo (-r₁) r₁)) := by
    obtain ⟨t1, t2⟩ := times hR hl hc hrun
    have hk : ∀ x ∈ Ioo (-r₁) r₁, ∀ y ∈ Ioo (-r₁) r₁, tme B f x < tme B f y → κ (tme B f x) < κ (tme B f y) := fun x hx y hy h =>
      k1 (Ioo_subset_Icc_self (ins x (is1 (Ioo_subset_Icc_self hx)))) (Ioo_subset_Icc_self (ins y (is1 (Ioo_subset_Icc_self hy)))) h
    have hi : ∀ {x}, x ∈ Ioo (-r₁) r₁ → x ∈ Icc (-r) r := fun hx => Ioo_subset_Icc_self (is1 (Ioo_subset_Icc_self hx))
    cases e
    · exact t1 fun x hx y hy h => hk x hx y hy (tm x (hi hx) y (hi hy) h)
    · exact t2 fun x hx y hy h => hk y hy x hx (tm x (hi hx) y (hi hy) h)
  -- the time on the moving path of a capacity time
  obtain ⟨κ₂, R, hrun₂⟩ := N62_8Fin.stage_clock hR hl 0
  set σ : ℝ≥0 → ℝ := fun s => Function.invFun (ext B) (value (D.chart (pt (st.η s)))) with hσ
  have key : ∀ s : ℝ≥0, (s : ℝ≥0∞) < st.life → ∃ u ∈ Ico (0 : ℝ) 1, κ₂ u = s ∧ ∃ t ∈ Icc α β, κ t = u ∧ σ s = t ∧ B.run t = D.chart (pt (st.η s)) := fun s hs => by
    obtain ⟨u, hu, rfl⟩ := R.surj s hs
    obtain ⟨t, ht, rfl⟩ := k4 u (Ico_subset_Icc_self hu)
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨St.pos.trans ht.1, ht.2.trans St.le⟩
    have h1 : B.run t = D.chart (pt (st.η (κ₂ (κ t)))) := by
      rw [← hrun₂ _ hu, hpath, k5 t ht, (back hM (St.sub t ht)).2]
    refine ⟨κ t, hu, rfl, t, ht, rfl, ?_, h1⟩
    simp only [hσ]
    rw [← h1, ← Arm.ext_mid ht1]; exact Function.leftInverse_invFun Q.proper.inj t
  have σm : ∀ s u : ℝ≥0, s < u → (u : ℝ≥0∞) < st.life → σ s < σ u := fun s u h hu => by
    obtain ⟨a1, b1, c1, d1, e1, f1, g1, -⟩ := key s ((ENNReal.coe_lt_coe.2 h).trans hu)
    obtain ⟨a2, b2, c2, d2, e2, f2, g2, -⟩ := key u hu
    rw [g1, g2]
    refine (k1.lt_iff_lt e1 e2).1 ?_
    rw [f1, f2]
    exact (R.mono.lt_iff_lt b1 b2).1 (by rw [c1, c2]; exact h)
  have σθ : ∀ x ∈ Ioo (-r₁) r₁, σ (θ x) = tme B f x := fun x hx => by
    have h1 : value (D.chart (pt (st.η (θ x)))) = f x := by
      rw [← hθ.val x hx, rd _ (real_cl r0 (Ioo_subset_Icc_self hx))]; rfl
    simp only [hσ]; rw [h1]; rfl
  -- a smaller half disk, with a bound of the times
  set r₂ := r₁ / 2 with hr₂
  have q0 : 0 < r₂ := by positivity
  have q1 : r₂ < r₁ := by rw [hr₂]; linarith
  have is2 : Ioo (-r₂) r₂ ⊆ Ioo (-r₁) r₁ := Ioo_subset_Ioo (by linarith) q1.le
  have mR : r₂ ∈ Ioo (-r₁) r₁ := ⟨by linarith, q1⟩
  have mL : -r₂ ∈ Ioo (-r₁) r₁ := ⟨by linarith, by linarith⟩
  set t' : ℝ≥0 := e.select (θ r₂) (θ (-r₂)) with ht'
  have ht1 : (t' : ℝ≥0∞) < st.life := by rw [ht']; cases e; exacts [hθ.lt _ mR, hθ.lt _ mL]
  have hθt : ∀ x ∈ Ioo (-r₂) r₂, 0 < θ x ∧ θ x < t' := fun x hx => by
    rw [ht']
    cases e
    · exact ⟨(show (0 : ℝ≥0) ≤ _ from bot_le).trans_lt (hθm mL (is2 hx) hx.1), hθm (is2 hx) mR hx.2⟩
    · exact ⟨(show (0 : ℝ≥0) ≤ _ from bot_le).trans_lt (hθm (is2 hx) mR hx.2), hθm mL (is2 hx) hx.1⟩
  have P := pth_of hR ht1.le
  obtain ⟨S, hS⟩ := exists_sec P (by have := hθt 0 ⟨by linarith, q0⟩; exact this.1.trans this.2)
  have X : Shr st r₂ ψ θ e := by
    refine ⟨q0, ψc.mono (sub2 q1.le), ψj.mono (sub2 q1.le), ψd.mono (half_mono q1.le), fun z hz => ?_, hθ.sub (by linarith) q1.le, ?_⟩
    · have hz' := half_mono q1.le hz
      have hz2 := half_mono r1.le hz'
      show ψ z ∈ H \ st.path.finiteTrace
      rw [hpath, ← (ψi z hz').1]
      exact (N78_Myi.cell_all hI o hD).2 (f z) (hU z hz2) (hoff z hz2)
    · cases e
      · exact hθm.mono is2
      · exact hθm.mono is2
  -- the argument of the divided differences of the reading
  have loc : ∀ z ∈ closure (halfDisk r₁), localCoord D.chart (ψ z) = f z := fun z hz => by
    show value (D.chart (pt (ψ z))) = _; rw [rd z hz]; rfl
  have hT₀ : PairLift (closure (halfDisk r₂)) ψ fun z w => T z w - T' (ψ z) (ψ w) := by
    have s2 := sub2 q1.le
    have nψ : ∀ z ∈ closure (halfDisk r₂), ∀ w ∈ closure (halfDisk r₂), z ≠ w → ψ z ≠ ψ w := fun z hz w hw h e1 => h (ψj (s2 hz) (s2 hw) e1)
    refine ⟨?_, fun z hz w hw hne => ⟨?_, ?_⟩⟩
    · refine (Ft.1.1.mono fun q hq => ⟨cs1 (s2 hq.1), cs1 (s2 hq.2.1), hq.2.2⟩).sub ?_
      exact hF.1.1.comp (f := fun q : ℂ × ℂ => (ψ q.1, ψ q.2)) (((ψc.mono s2).comp continuousOn_fst fun q hq => hq.1).prodMk
        ((ψc.mono s2).comp continuousOn_snd fun q hq => hq.2.1)) fun q hq => ⟨ψcl _ (s2 hq.1), ψcl _ (s2 hq.2.1), nψ _ hq.1 _ hq.2.1 hq.2.2⟩
    · have h1 := (Ft.1.2 z (cs1 (s2 hz)) w (cs1 (s2 hw)) hne).1
      have h2 := (hF.1.2 _ (ψcl z (s2 hz)) _ (ψcl w (s2 hw)) (nψ z hz w hw hne)).1
      rw [loc z (s2 hz), loc w (s2 hw)] at h2
      have h4 := N78_Mue.argOf_div h1 h2
      have h5 : f w - f z ≠ 0 := sub_ne_zero.2 fun h => hne (fi (cs1 (s2 hw)) (cs1 (s2 hz)) h).symm
      have h6 : ψ w - ψ z ≠ 0 := sub_ne_zero.2 (nψ z hz w hw hne).symm
      have h7 : w - z ≠ 0 := sub_ne_zero.2 hne.symm
      convert h4 using 1
      field_simp
    · show T z w - T' (ψ z) (ψ w) = T w z - T' (ψ w) (ψ z)
      rw [(Ft.1.2 z (cs1 (s2 hz)) w (cs1 (s2 hw)) hne).2, (hF.1.2 _ (ψcl z (s2 hz)) _ (ψcl w (s2 hw)) (nψ z hz w hw hne)).2]
  have hdg : ∀ z ∈ halfDisk r₂, Tendsto (fun w => T z w - T' (ψ z) (ψ w)) (𝓝[≠] z) (𝓝 (a z - τ (ψ z))) := fun z hz => by
    have hz' := half_mono q1.le hz
    have hn : halfDisk r₂ ∈ 𝓝 z := (QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds hz
    have hψz : ContinuousAt ψ z := ψc.continuousAt (mem_of_superset hn (subset_closure.trans (sub2 q1.le)))
    refine (Ft.2.1 z (half_mono r1.le hz')).sub ((hF.2.1 _ (ψi z hz').2).comp (f := fun w : ℂ => (ψ z, ψ w)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · exact (ContinuousAt.prodMk continuousAt_const hψz).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with w hw hw2
      exact fun h => hw (ψj (sub2 q1.le (subset_closure hz)) (sub2 q1.le (subset_closure hw2)) h).symm
  have main := half_level X (hpath ▸ En) ht1.le (fun x hx => (hθt x hx).2) hS hT₀ hdg fun x hx y hy hxy => by
    have hx1 := is2 hx
    have hy1 := is2 hy
    have hx2 := Ioo_subset_Icc_self (is1 (Ioo_subset_Icc_self hx1))
    have hy2 := Ioo_subset_Icc_self (is1 (Ioo_subset_Icc_self hy1))
    have h1 := move_turn hI o hD St hF hW P hS (σ := σ) (fun s hs u hu h => σm s u h ((ENNReal.coe_lt_coe.2 hu.2).trans ht1)) (fun s hs => by
      obtain ⟨-, -, -, t, ht, -, h2, h3⟩ := key s ((ENNReal.coe_lt_coe.2 hs.2).trans ht1)
      rw [h2]; exact ⟨⟨St.pos.trans ht.1, ht.2.trans St.le⟩, h3⟩) (hθt x hx) (hθt y hy) hxy
    have h2 : tme B f x < tme B f y := by rw [← σθ x hx1, ← σθ y hy1]; exact σm _ _ hxy (hθ.lt y hy1)
    have h3 : logSecants univ (ext B) (tme B f x) (tme B f y) = T (x : ℝ) (y : ℝ) + e.select 0 π :=
      Ft.2.2 x hx2 y hy2 _ (fx x hx2).1 _ (fx y hy2).1 (fx x hx2).2.1 (fx y hy2).2.1 h2
    rw [σθ x hx1, σθ y hy1, h3, ← hθ.val x hx1, ← hθ.val y hy1] at h1
    linarith
  refine main.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) r0)] with z h1 h2
  rw [(ψi z ⟨h1, h2⟩).1, hpath]; ring

end IGBlueprint.Lib.N78_Myh
