import IGBlueprint.Lib.N29_13FinPar
import IGBlueprint.Lib.N29_13FinLps

/-!
# Node 29.13: the two ends of a simple loop do not come in together

`straight_index`: along a straightened strand all short secants have one and the same branch. `no_matchedIn`: a strand
which comes in at the end of a simple loop as it came in at its start would have a gap zero, which is not odd.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N27_1Fin (eo)

variable {z : ℝ → ℂ} {ℓ : ℝ × ℝ → ℂ} {a b v v' k : ℝ} {c c' : Passage} {N : ℤ}

/-- One branch for the incoming and the outgoing secants of a straight strand. -/
theorem straight_index {f : Flattening} (hc : c.localArc v) (hf : f.straight c v) :
    ∃ m : ℤ, ∃ η > 0, ∀ r ∈ Icc (v - η) (v + η), ∀ r' ∈ Icc (v - η) (v + η), r < r' →
      (f.F (c.pos r)).im = 0 ∧ (f.F (c.pos r)).re < (f.F (c.pos r')).re ∧
        c.arg r r' + f.L (c.pos r) (c.pos r') = fullTurn * m := by
  obtain ⟨d, hd, -, hcc, hci, hs1, hs2⟩ := hc
  obtain ⟨hL, -, M, hM, hmono, him⟩ := hf
  obtain ⟨η, hη, hηs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hM (Icc_mem_nhds (show v - d < v by linarith) (show v < v + d by linarith)))
  rw [Real.closedBall_eq_Icc] at hηs
  set J := Icc (v - η) (v + η) with hJ
  have hD : ∀ q ∈ secantDomain J, q ∈ secantDomain (Icc (v - d) (v + d)) := fun q ⟨h1, h2, h3⟩ =>
    ⟨(hηs h1).2, (hηs h2).2, h3⟩
  have hne : ∀ q ∈ secantDomain J, c.pos q.1 ≠ c.pos q.2 := fun q hq h =>
    hq.2.2.ne (hci (hηs hq.1).2 (hηs hq.2.1).2 h)
  have c1 : ContinuousOn (fun q : ℝ × ℝ => c.pos q.1) (secantDomain J) :=
    hcc.comp continuousOn_fst fun q hq => (hηs hq.1).2
  have c2 : ContinuousOn (fun q : ℝ × ℝ => c.pos q.2) (secantDomain J) :=
    hcc.comp continuousOn_snd fun q hq => (hηs hq.2.1).2
  have hpos : ∀ q ∈ secantDomain J, f.F (c.pos q.2) - f.F (c.pos q.1) =
      (((f.F (c.pos q.2)).re - (f.F (c.pos q.1)).re : ℝ) : ℂ) ∧
      0 < (f.F (c.pos q.2)).re - (f.F (c.pos q.1)).re := fun q hq => by
    refine ⟨Complex.ext (by simp) ?_, sub_pos.2 (hmono (hηs hq.1).1 (hηs hq.2.1).1 hq.2.2)⟩
    simp [him _ (hηs hq.1).1, him _ (hηs hq.2.1).1]
  have hn : (secantDomain J).Nonempty :=
    ⟨(v, v + η), ⟨by linarith, by linarith⟩, ⟨by linarith, le_rfl⟩, by show v < v + η; linarith⟩
  obtain ⟨m, hm⟩ := lift_const (f := fun q => c.arg q.1 q.2 + f.L (c.pos q.1) (c.pos q.2)) (g := fun _ => 0)
    (B := fun q => f.F (c.pos q.2) - f.F (c.pos q.1)) (convex_secant (convex_Icc _ _)).isPreconnected hn
    ((hs1.mono hD).add (hL.1.comp (c1.prodMk c2) fun q hq => ⟨trivial, trivial, hne q hq⟩))
    continuousOn_const
    (fun q hq => by
      have h1 := N32_1Fin.argOf_mul (hs2 q (hD q hq)) (hL.2 _ trivial _ trivial (hne q hq)).1
      rwa [mul_div_cancel₀ _ (sub_ne_zero.2 (hne q hq).symm)] at h1)
    (fun q hq => by
      obtain ⟨h1, h2⟩ := hpos q hq
      rw [h1]
      refine ⟨Complex.ofReal_ne_zero.2 h2.ne', ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg h2.le]
      simp [cis])
  exact ⟨m, η, hη, fun r hr r' hr' h => ⟨him r (hηs hr).1, hmono (hηs hr).1 (hηs hr').1 h,
    by simpa using hm (r, r') ⟨hr, hr', h⟩⟩⟩

/-- **The ends of a simple loop are not matched.** -/
theorem no_matchedIn (hk : chi k ≠ 0) (hz : Continuous z) (hab : a < b) (he : z a = z b)
    (hinj : InjOn z (Ico a b)) (hℓ : ContinuousOn ℓ (Dom a b))
    (heℓ : ∀ q ∈ Dom a b, Complex.exp (ℓ q) = z q.2 - z q.1)
    (hPa : Ph z ℓ a b c a v N) (hPb : Ph z ℓ a b c' b v' N) (ho : c.offset = c'.offset) (hc : c.localArc v)
    (hco : Co (neg c'.pos) (neg c.pos) (-v') (-v)) (hi : c.matchedIn c' k v v') : False := by
  obtain ⟨fl, hst0⟩ := exists_flat (locArc_of hc)
  have hst : fl.straight c v := hst0
  obtain ⟨m, η, hη, hidx⟩ := straight_index hc hst
  have hx : c.pos v = Complex.exp (z a) := hPa.germ.pos
  have h0 : fl.F (Complex.exp (z a)) = 0 := by rw [← hx]; exact hst.2.1
  have hch := chart_of hst.1 h0
  have hst' : fl.straight (pass (ex z)) a := hPa.germ.straight (f := fl) hst
  obtain ⟨M, hM, hmono, him⟩ := hst'.2.2
  have haM := mem_of_mem_nhds hM
  have hre0 : (fl.F (ex z a)).re = 0 := by
    have : fl.F (ex z a) = 0 := h0
    rw [this]; rfl
  have hv : v ∈ Icc (v - η) (v + η) := ⟨by linarith, by linarith⟩
  -- the strand before the end is the strand before the start, with the same heights
  have hback : ∀ᶠ r' in 𝓝[<] v', ∃ r ∈ Icc (v - η) (v + η), r < v ∧ c.pos r = c'.pos r' ∧
      c.arg r v = c'.arg r' v' := by
    obtain ⟨u, hu, w, hw, huv, hwv, -, hag⟩ := hi
    obtain ⟨q, hq, σ, hσ0, hσ⟩ := hco
    have hq : -v' < q := hq
    have hev := hag v ⟨huv.le, le_rfl⟩ v' ⟨hwv.le, le_rfl⟩ (by rw [hx, he]; exact hPb.germ.pos.symm)
    have hT : Tendsto (fun r' : ℝ => -r') (𝓝[<] v') (𝓝[Icc (-v') q] (-v')) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto v').mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (show -q < v' by linarith)] with r hr
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hτ : Tendsto (fun r' : ℝ => -σ (-r')) (𝓝[<] v') (𝓝 v) := by
      have h1 : Tendsto σ (𝓝[Icc (-v') q] (-v')) (𝓝 (-v)) := hσ0 ▸ hσ.cont (-v') ⟨le_rfl, hq.le⟩
      simpa using (h1.comp hT).neg
    have hid : Tendsto (fun r' : ℝ => r') (𝓝[<] v') (𝓝 v') := tendsto_id.mono_left nhdsWithin_le_nhds
    have h2 := ((hτ.prodMk_nhds hid).prodMk_nhds
      ((tendsto_const_nhds (x := v)).prodMk_nhds (tendsto_const_nhds (x := v')))).eventually hev
    filter_upwards [h2, hτ.eventually (Icc_mem_nhds (show v - η < v by linarith) (show v < v + η by linarith)),
      hτ.eventually (Ioi_mem_nhds huv), Ioo_mem_nhdsLT hwv, Ioo_mem_nhdsLT (show -q < v' by linarith)]
      with r' g1 g2 g3 g4 g5
    have m1 : -r' ∈ Icc (-v') q := ⟨by linarith [g5.2], by linarith [g5.1]⟩
    have g6 : -σ (-r') < v := by
      have : σ (-v') < σ (-r') := hσ.mono ⟨le_rfl, hq.le⟩ m1 (by linarith [g5.2])
      linarith
    have g7 : c.pos (-σ (-r')) = c'.pos r' := by
      have : c.pos (-σ (-r')) = c'.pos (- -r') := hσ.pos (-r') m1
      rwa [neg_neg] at this
    refine ⟨_, g2, g6, g7, ?_⟩
    have g8 : c.offset + chi k * c.arg (-σ (-r')) v = c'.offset + chi k * c'.arg r' v' :=
      g1 ⟨le_of_lt g3, g6.le⟩ ⟨g4.1.le, g4.2.le⟩ ⟨huv.le, le_rfl⟩ ⟨hwv.le, le_rfl⟩ g6 g4.2 g7
        (by rw [hx, he]; exact hPb.germ.pos.symm)
    rw [ho] at g8
    exact mul_left_cancel₀ hk (add_left_cancel g8)
  suffices hodd : ∃ j : ℤ, (((m - N) - (m - N) : ℤ) : ℝ) = 2 * j - Side.left.sign by
    obtain ⟨j, hj⟩ := hodd
    have h1 : ((2 * j + 1 : ℤ) : ℝ) = 0 := by
      push_cast at hj ⊢
      simp only [Side.sign] at hj
      linarith
    have h2 : (2 * j + 1 : ℤ) = 0 := by exact_mod_cast h1
    omega
  refine loop_parity (e := .left) (m := m - N) (n := m - N) hab hz.continuousOn he hinj hℓ heℓ hch ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hM] with r h6 h7
    refine ⟨him r h7, ?_⟩
    have := hmono haM h7 h6
    exact hre0 ▸ this
  · filter_upwards [hPb.left le_rfl hab hback] with r ⟨r', ⟨q, q1, q2, q3, _⟩, _, q5, _⟩
    have h1 := (hidx q q1 v hv q2).1
    rw [q3, q5] at h1
    show 0 ≤ _ * (fl.F (ex z r)).im
    rw [h1, mul_zero]
  · have hfwd : ∀ᶠ r' in 𝓝[>] v, r' ∈ Icc (v - η) (v + η) ∧ v < r' := by
      have g1 : Icc (v - η) (v + η) ∈ 𝓝[>] v := mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (show v - η < v by linarith) (show v < v + η by linarith))
      filter_upwards [g1, self_mem_nhdsWithin] with r' g2 g3
      exact ⟨g2, g3⟩
    filter_upwards [hPa.right le_rfl hab hfwd] with r ⟨r', ⟨q1, q1'⟩, q2, q3, q4⟩
    have q5 := (hidx v hv r' q1 q1').2.2
    rw [q2, q3, q4, yarg] at q5
    push_cast
    show _ + (_ + fl.L (ex z a) (ex z r)) = _
    linarith
  · filter_upwards [hPb.left le_rfl hab hback] with r ⟨r', ⟨q, q1, q2, q3, q3'⟩, q4, q5, q6⟩
    obtain ⟨h1, h1', h2⟩ := hidx q q1 v hv q2
    -- the point is on the incoming half-line
    have hneg : (fl.F (ex z r)).im = 0 ∧ (fl.F (ex z r)).re < 0 := by
      have h4 : fl.F (c.pos v) = 0 := hst.2.1
      rw [h4, q3, q5] at h1'
      rw [q3, q5] at h1
      exact ⟨h1, h1'⟩
    have h3 : Flattening.halfArg .left (-fl.F (ex z r)) = 0 := by
      have e1 : (-fl.F (ex z r)).im = 0 := by simp [hneg.1]
      have e2 : 0 < (-fl.F (ex z r)).re := by simpa using hneg.2
      have := hf_pos .right e1 e2
      simpa [hf, Side.opp] using this
    rw [q3', q3, hx, he, q5, q6, yarg] at h2
    push_cast
    show _ + (_ + fl.L (ex z r) (ex z b)) = Flattening.halfArg .left (-fl.F (ex z r)) + _
    rw [h3]
    have : fl.L (ex z r) (Complex.exp (z b)) = fl.L (ex z r) (ex z b) := rfl
    linarith

end IGBlueprint.Lib.N29_13Fin
