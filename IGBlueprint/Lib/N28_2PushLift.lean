import IGBlueprint.Lib.N28_2ContactDefs
import IGBlueprint.Lib.N28_2HeightOfBase
import IGBlueprint.Lib.N27_3_Transport
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_2Bank

/-! Node 28.2, step 8 of `push_cap`: the chart of a helper record is pushed forward by the gate
chart. The lifts of the turns add up, with one constant `κ`, a multiple of the full turn, which
compensates the two offsets. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2
open IGBlueprint.Lib.N34_4
open IGBlueprint.Lib.N27_5 (Lab Draw diskLaw0)

/-- The chart of `R` followed by the gate chart, with the turn moved by `κ`. -/
def pushChart (C : GateChart) (R : RecordCap) (κ : ℝ) : Sector :=
  ⟨2, C.map ∘ R.chart.f,
    fun z w => R.chart.turn z w + C.turn (R.chart.f z) (R.chart.f w) + κ⟩

def pushArg (C : GateChart) (R : RecordCap) (κ : ℝ) : ℂ → ℝ :=
  fun z => R.arg z + C.arg (R.chart.f z) + κ

theorem argOf_add_turns {x : ℝ} {z : ℂ} (h : ArgOf x z) (n : ℤ) : ArgOf (x + fullTurn * n) z :=
  ⟨h.1, by rw [N27_3.cis_add, N27_3.cis_fullTurn, mul_one]; exact h.2⟩

/-- The incoming bank looks along `0` or `π` at the origin of the sector. -/
theorem argOf_incoming {e : Side} {y : ℝ} (hy : y ∈ e.ray) :
    ArgOf (e.select 0 π) ((0 : ℂ) - y) := by
  have h0 : 0 < e.sign * y := hy
  cases e
  · have hs : y < 0 := by simpa [Side.sign] using h0
    have h1 : (0 : ℂ) - y = ((-y : ℝ) : ℂ) := by push_cast; ring
    rw [h1]
    refine ⟨by exact_mod_cast (neg_pos.2 hs).ne', ?_⟩
    rw [Complex.norm_of_nonneg (neg_pos.2 hs).le]
    simp [Side.select, cis]
  · have hs : 0 < y := by simpa [Side.sign] using h0
    have h1 : (0 : ℂ) - y = ((-y : ℝ) : ℂ) := by push_cast; ring
    rw [h1]
    refine ⟨by exact_mod_cast (neg_neg_of_pos hs).ne, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hs]
    simp [Side.select, cis, Complex.exp_pi_mul_I]

section Push

variable {C : GateChart} {O : Window} {R : RecordCap}

theorem push_injOn (hC : C.good O) (hi : InjOn R.chart.f (closure (halfDisk 2)))
    (hm : MapsTo R.chart.f (closure (halfDisk 2)) (points C.cap)) (κ : ℝ) :
    InjOn (pushChart C R κ).f (closure (halfDisk 2)) := hC.2.2.2.1.comp hi hm

/-- The composed divided differences are lifted by the sum of the two lifts. -/
theorem push_pairLift (hC : C.good O) (hc : ContinuousOn R.chart.f (closure (halfDisk 2)))
    (hi : InjOn R.chart.f (closure (halfDisk 2)))
    (hm : MapsTo R.chart.f (closure (halfDisk 2)) (points C.cap))
    (hL : PairLift (closure (halfDisk 2)) R.chart.f R.chart.turn) (n : ℤ) :
    PairLift (closure (halfDisk 2)) (pushChart C R (fullTurn * n)).f
      (pushChart C R (fullTurn * n)).turn := by
  obtain ⟨-, -, -, hCi, -, -, hCL, -⟩ := hC
  constructor
  · have h1 : ContinuousOn (fun z : ℂ × ℂ => (R.chart.f z.1, R.chart.f z.2))
        {z | z.1 ∈ closure (halfDisk 2) ∧ z.2 ∈ closure (halfDisk 2) ∧ z.1 ≠ z.2} :=
      (hc.comp continuousOn_fst fun z hz => hz.1).prodMk
        (hc.comp continuousOn_snd fun z hz => hz.2.1)
    have h2 := hCL.1.comp h1 fun z hz =>
      ⟨hm hz.1, hm hz.2.1, fun h => hz.2.2 (hi hz.1 hz.2.1 h)⟩
    exact (hL.1.add h2).add continuousOn_const
  · intro z hz w hw hne
    have hne' : R.chart.f z ≠ R.chart.f w := fun h => hne (hi hz hw h)
    obtain ⟨h1, h2⟩ := hL.2 z hz w hw hne
    obtain ⟨h3, h4⟩ := hCL.2 _ (hm hz) _ (hm hw) hne'
    refine ⟨argOf_add_turns ?_ n, ?_⟩
    · have h5 := N27_2.arg_mul h1 h3
      have h6 : (R.chart.f w - R.chart.f z) / (w - z) *
          ((C.map (R.chart.f w) - C.map (R.chart.f z)) / (R.chart.f w - R.chart.f z)) =
          (C.map (R.chart.f w) - C.map (R.chart.f z)) / (w - z) := by
        have h7 : R.chart.f w - R.chart.f z ≠ 0 := sub_ne_zero.2 hne'.symm
        have h8 : w - z ≠ 0 := sub_ne_zero.2 hne.symm
        field_simp
      rw [h6] at h5
      exact h5
    · show R.chart.turn z w + C.turn (R.chart.f z) (R.chart.f w) + _ =
        R.chart.turn w z + C.turn (R.chart.f w) (R.chart.f z) + _
      rw [h2, h4]

theorem push_withLift (hC : C.good O) (hr : R.chart.r = 2) (hl : R.chart.withLift R.arg)
    (hc : ContinuousOn R.chart.f (closure (halfDisk 2)))
    (hd : DifferentiableOn ℂ R.chart.f (halfDisk 2))
    (hi : InjOn R.chart.f (closure (halfDisk 2)))
    (hm : MapsTo R.chart.f (closure (halfDisk 2)) (points C.cap)) (n : ℤ) :
    (pushChart C R (fullTurn * n)).withLift (pushArg C R (fullTurn * n)) := by
  obtain ⟨-, -, hCd, -, -, hCl, -, hCt⟩ := hC
  obtain ⟨⟨hac, haA⟩, hat⟩ := hl
  rw [hr] at hac haA hat
  have hop : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hsub : halfDisk 2 ⊆ closure (halfDisk 2) := subset_closure
  have hm' : MapsTo R.chart.f (halfDisk 2) (points C.cap) := hm.mono_left hsub
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (hac.add (hCl.1.comp (hc.mono hsub) hm')).add continuousOn_const
  · intro z hz
    have h1 : HasDerivAt R.chart.f (deriv R.chart.f z) z :=
      (hd.differentiableAt (hop.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt C.map (deriv C.map (R.chart.f z)) (R.chart.f z) :=
      (hCd.differentiableAt (C.cap.isOpen.mem_nhds (hm' hz))).hasDerivAt
    have h3 : deriv (pushChart C R (fullTurn * n)).f z =
        deriv R.chart.f z * deriv C.map (R.chart.f z) :=
      (h2.comp z h1).deriv.trans (mul_comm _ _)
    rw [h3]
    exact argOf_add_turns (N27_2.arg_mul (haA z hz) (hCl.2 _ (hm' hz))) n
  · intro z hz
    have h1 : Tendsto R.chart.f (𝓝[≠] z) (𝓝[≠] (R.chart.f z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((hd.differentiableAt (hop.mem_nhds hz)).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hop.mem_nhds hz)] with w hw hw'
        exact fun h => hw (hi (hsub hw') (hsub hz) h)
    exact ((hat z hz).add ((hCt _ (hm' hz)).comp h1)).add tendsto_const_nhds

/-- The chart of a record pushed forward by the gate chart realizes the two passages which the
gate arms carry, and the last bank keeps its angle. The constant is a whole number of turns. -/
theorem push_realizes {A B a b : Passage} {e : Side} {o j χ : ℝ} {F G : ℝ → ℝ} (hC : C.good O)
    (hr : R.chart.r = 2)
    (hm : MapsTo R.chart.f (closure (halfDisk 2)) (points C.cap)) {x y : ℝ → ℝ}
    (hR : R.chart.realizes e a b R.old R.incoming x y)
    (hang : ∀ᶠ v in 𝓝[<] R.incoming, b.arg v R.incoming - R.chart.turn (y v) 0 = e.select 0 π)
    (hχ : χ ≠ 0) (hB : B.localArc j)
    (hF : Tendsto F (𝓝[>] o) (𝓝[>] R.old)) (hF0 : C.map (a.pos R.old) = A.pos o)
    (hFp : ∀ᶠ z in 𝓝[>] o, C.map (a.pos (F z)) = A.pos z)
    (hG : Tendsto G (𝓝[<] j) (𝓝[<] R.incoming)) (hG0 : C.map (b.pos R.incoming) = B.pos j)
    (hGp : ∀ᶠ z in 𝓝[<] j, C.map (b.pos (G z)) = B.pos z)
    (hGa : ∀ᶠ z in 𝓝[<] j, B.offset + χ * B.arg z j =
      b.offset + χ * (b.arg (G z) R.incoming + C.turn (b.pos (G z)) (b.pos R.incoming))) :
    ∃ n : ℤ, B.offset + χ * (fullTurn * n) = b.offset ∧
      (pushChart C R (fullTurn * n)).realizes e A B o j (x ∘ F) (y ∘ G) ∧
      ∀ᶠ z in 𝓝[<] j, B.arg z j - (pushChart C R (fullTurn * n)).turn ((y ∘ G) z) 0 =
        e.select 0 π := by
  unfold Sector.realizes at hR
  rw [hr] at hR
  obtain ⟨-, hc, hi, hd, hL, h0a, h0b, hx, hy, hxa, hyb⟩ := hR
  have h02 : (0 : ℂ) ∈ closure (halfDisk 2) := by
    simpa using N27_2.mem_sector (r := 2) (z := 0) (by norm_num)
  -- the reading of the last bank near the meeting
  have key : ∀ᶠ z in 𝓝[<] j, B.arg z j - (pushChart C R 0).turn (y (G z)) 0 =
      e.select 0 π + (b.offset - B.offset) / χ := by
    filter_upwards [hGa, hG.eventually hang, hG.eventually hyb] with z h1 h2 h3
    have h4 : B.arg z j = (b.offset - B.offset) / χ +
        (b.arg (G z) R.incoming + C.turn (b.pos (G z)) (b.pos R.incoming)) := by
      field_simp
      linear_combination h1
    show B.arg z j - (R.chart.turn (y (G z)) 0 + C.turn (R.chart.f (y (G z))) (R.chart.f 0) + 0) = _
    rw [h4, h3.2, h0b]
    linear_combination h2
  -- the constant is a whole number of turns
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (b.offset - B.offset) / χ = fullTurn * n := by
    have hev : ∀ᶠ z in 𝓝[<] j, ((y (G z) : ℝ) : ℂ) ∈ closure (halfDisk 2) :=
      ((hy.comp hG).eventually (Ioo_mem_nhds (show (-2 : ℝ) < 0 by norm_num) two_pos)).mono
        fun z hz => N27_2.mem_sector (abs_lt.2 hz)
    have h1 : Tendsto (fun z : ℝ => (z, j)) (𝓝[<] j) (𝓝 (j, j)) :=
      ((by fun_prop : Continuous fun z : ℝ => (z, j)).continuousAt).mono_left nhdsWithin_le_nhds
    obtain ⟨z, ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := (((((key.and hev).and
      (hG.eventually hyb)).and (h1.eventually (argOf_near hB))).and hGp).and
      self_mem_nhdsWithin).exists
    have hy0 : ((y (G z) : ℝ) : ℂ) ≠ 0 := by
      intro h
      have h8 : (0 : ℝ) < e.sign * y (G z) := h4.1
      rw [Complex.ofReal_eq_zero.1 h, mul_zero] at h8
      exact lt_irrefl _ h8
    have h8 := ((push_pairLift hC hc hi hm hL 0).2 _ h3 0 h02 hy0).1
    have h9 := N27_2.arg_mul h8 (argOf_incoming h4.1)
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hy0.symm)] at h9
    have h10 : (pushChart C R (fullTurn * (0 : ℤ))).f 0 -
        (pushChart C R (fullTurn * (0 : ℤ))).f (y (G z)) = B.pos j - B.pos z := by
      show C.map (R.chart.f 0) - C.map (R.chart.f (y (G z))) = _
      rw [h0b, h4.2, hG0, h6]
    rw [h10] at h9
    obtain ⟨n, hn⟩ := N27_5.argOf_sub (h5 h7) h9
    refine ⟨n, ?_⟩
    have h11 : (pushChart C R (fullTurn * (0 : ℤ))).turn (y (G z)) 0 =
        (pushChart C R 0).turn (y (G z)) 0 := by simp
    rw [h11] at hn
    linear_combination hn - h2
  refine ⟨n, ?_, ?_, ?_⟩
  · have h1 : χ * ((b.offset - B.offset) / χ) = b.offset - B.offset := by field_simp
    rw [← hn]
    linear_combination h1
  · refine ⟨two_pos, ?_, push_injOn hC hi hm _, ?_, push_pairLift hC hc hi hm hL n, ?_, ?_,
      hx.comp hF, hy.comp hG, ?_, ?_⟩
    · exact hC.2.2.1.continuousOn.comp hc hm
    · exact hC.2.2.1.comp hd (hm.mono_left subset_closure)
    · show C.map (R.chart.f 0) = _
      rw [h0a, hF0]
    · show C.map (R.chart.f 0) = _
      rw [h0b, hG0]
    · filter_upwards [hF.eventually hxa, hFp] with z h1 h2
      refine ⟨h1.1, ?_⟩
      show C.map (R.chart.f (x (F z))) = _
      rw [h1.2, h2]
    · filter_upwards [hG.eventually hyb, hGp] with z h1 h2
      refine ⟨h1.1, ?_⟩
      show C.map (R.chart.f (y (G z))) = _
      rw [h1.2, h2]
  · filter_upwards [key] with z h1
    have h2 : (pushChart C R (fullTurn * n)).turn ((y ∘ G) z) 0 =
        (pushChart C R 0).turn (y (G z)) 0 + fullTurn * n := by
      simp [pushChart]
    rw [h2, ← hn]
    linear_combination h1

end Push

/-! ## The two arms of a contact -/

/-- A ride is followed to the right of every time before its end. -/
theorem ride_right {A a : Passage} {k r s o : ℝ} {f : ℝ → ℝ} (h : Rides A a k r s f)
    (ho : o ∈ Ico r s) : Tendsto f (𝓝[>] o) (𝓝[>] (f o)) := by
  have ho' : o ∈ Icc r s := Ico_subset_Icc_self ho
  have h1 : Icc r s ∈ 𝓝[>] o :=
    mem_of_superset (Ioo_mem_nhdsGT ho.2) fun z hz => ⟨ho.1.trans hz.1.le, hz.2.le⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (h.2.2.2.1 o ho').tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 h1))
  · filter_upwards [self_mem_nhdsWithin, h1] with z hz hz'
    exact h.2.2.1 ho' hz' hz

theorem ride_left {A a : Passage} {k r s j : ℝ} {f : ℝ → ℝ} (h : Rides A a k r s f)
    (hj : j ∈ Ioc r s) : Tendsto f (𝓝[<] j) (𝓝[<] (f j)) := by
  have hj' : j ∈ Icc r s := Ioc_subset_Icc_self hj
  have h1 : Icc r s ∈ 𝓝[<] j :=
    mem_of_superset (Ioo_mem_nhdsLT hj.1) fun z hz => ⟨hz.1.le, hz.2.le.trans hj.2⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (h.2.2.2.1 j hj').tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 h1))
  · filter_upwards [self_mem_nhdsWithin, h1] with z hz hz'
    exact h.2.2.1 hz' hj' hz

/-- **Step 8 of `push_cap`.** Let `o` and `j` be the times of the true strands which correspond
to the two times of a helper record. Then the pushed chart is a sector of the true strands at
`o`, `j`, with a lift and with the prescribed angle of the last bank. -/
theorem push_lift {F : Frame} {p : Seed} {x : PlanePair p} {y : Draw} {t : ℝ}
    (hk : flowing p.q) (hx : PlaneReg p x) {K : ContactData F p x y t} {f : Fld F.V}
    (P : HelperPacket K f) {u v r : ℝ} {R : RecordCap} {M Q : Set ℂ} {q : ℂ → ℂ}
    (hcap : capData P.C P.e P.a P.b P.s P.t' u v r R M Q q) {o j : ℝ}
    (ho : o ∈ Ico K.a K.d) (ho' : K.f₀ o ∈ Ioo P.l P.r) (hoR : P.φ (K.f₀ o) = R.old)
    (hj : j ∈ Ioc K.b K.s) (hj' : K.f₁ j ∈ Ioo P.m P.n) (hjR : P.ψ (K.f₁ j) = R.incoming) :
    ∃ κ : ℝ, K.B.offset + chi p.q * κ = P.b.offset ∧
      (pushChart P.C R κ).withLift (pushArg P.C R κ) ∧
      ∃ x' y', (pushChart P.C R κ).realizes P.e K.A K.B o j x' y' ∧
        ∀ᶠ z in 𝓝[<] j, K.B.arg z j - (pushChart P.C R κ).turn (y' z) 0 = P.e.select 0 π := by
  obtain ⟨⟨hval, -⟩, -, hMC, -, -, -, -, hqf, -, -, -, hqm, -⟩ := hcap
  obtain ⟨hr, hl, -, -, -, ⟨x', y', hR, hang⟩, -⟩ := hval
  have hm : MapsTo R.chart.f (closure (halfDisk 2)) (points P.C.cap) := fun z hz => by
    rw [← hqf hz]
    exact hMC (interior_subset (hqm (closure_mono (N26_2.halfDisk_mono (by norm_num)) hz)))
  have hCi := P.good.2.2.2.1
  obtain ⟨δ, L₀, -⟩ := N27_3.link_of_follows hCi P.fol₀ ho'
  obtain ⟨ε, L₁, -⟩ := N27_3.link_of_follows hCi P.fol₁ hj'
  have hF : Tendsto (P.φ ∘ K.f₀) (𝓝[>] o) (𝓝[>] R.old) := by
    rw [← hoR]
    have h : Tendsto P.φ (𝓝[>] (K.f₀ o)) (𝓝[>] (P.φ (K.f₀ o))) :=
      (N27_3.map_nhdsGT_mono L₀.pos L₀.mono L₀.cont).le
    exact h.comp (ride_right K.ride₀ ho)
  have hG : Tendsto (P.ψ ∘ K.f₁) (𝓝[<] j) (𝓝[<] R.incoming) := by
    rw [← hjR]
    have h : Tendsto P.ψ (𝓝[<] (K.f₁ j)) (𝓝[<] (P.ψ (K.f₁ j))) :=
      (N27_3.map_nhdsLT_mono L₁.pos L₁.mono L₁.cont).le
    exact h.comp (ride_left K.ride₁ hj)
  have hoI : o ∈ Icc K.a K.d := Ico_subset_Icc_self ho
  have hjI : j ∈ Icc K.b K.s := Ioc_subset_Icc_self hj
  have e₀ : ∀ᶠ z in 𝓝[>] o, z ∈ Icc K.a K.d :=
    mem_of_superset (Ioo_mem_nhdsGT ho.2) fun z hz => ⟨ho.1.trans hz.1.le, hz.2.le⟩
  have e₁ : ∀ᶠ z in 𝓝[<] j, z ∈ Icc K.b K.s :=
    mem_of_superset (Ioo_mem_nhdsLT hj.1) fun z hz => ⟨hz.1.le, hz.2.le.trans hj.2⟩
  have g₀ : ∀ᶠ z in 𝓝[>] o, K.f₀ z ∈ Icc (K.f₀ o - δ) (K.f₀ o + δ) :=
    ((ride_right K.ride₀ ho).mono_right nhdsWithin_le_nhds).eventually
      (Icc_mem_nhds (by linarith [L₀.pos]) (by linarith [L₀.pos]))
  have g₁ : ∀ᶠ z in 𝓝[<] j, K.f₁ z ∈ Icc (K.f₁ j - ε) (K.f₁ j + ε) :=
    ((ride_left K.ride₁ hj).mono_right nhdsWithin_le_nhds).eventually
      (Icc_mem_nhds (by linarith [L₁.pos]) (by linarith [L₁.pos]))
  have hpair : Tendsto (fun z : ℝ => (z, j)) (𝓝[<] j) (𝓝 (j, j)) :=
    ((by fun_prop : Continuous fun z : ℝ => (z, j)).continuousAt).mono_left nhdsWithin_le_nhds
  obtain ⟨n, h1, h2, h3⟩ := push_realizes (A := K.A) (B := K.B) (o := o) (j := j) (χ := chi p.q)
    P.good hr hm hR hang (N27_3.chi_pos' hk).ne' ((hx.strand K.i (F.m 1)).2.2 j) hF
    (by rw [← hoR, (L₀.pt _ L₀.self_mem).2, (K.ride₀.2.2.2.2.1 o hoI).2.2])
    (by
      filter_upwards [e₀, g₀] with z hz hz'
      exact (L₀.pt _ hz').2.trans (K.ride₀.2.2.2.2.1 z hz).2.2)
    hG (by rw [← hjR, (L₁.pt _ L₁.self_mem).2, (K.ride₁.2.2.2.2.1 j hjI).2.2])
    (by
      filter_upwards [e₁, g₁] with z hz hz'
      exact (L₁.pt _ hz').2.trans (K.ride₁.2.2.2.2.1 z hz).2.2)
    (by
      filter_upwards [e₁, g₁, hpair.eventually (K.ride₁.2.2.2.2.2 j hjI), self_mem_nhdsWithin]
        with z hz hz' hz2 hz3
      rw [← hjR]
      exact (hz2 hz hjI hz3).trans (L₁.arg _ hz' _ L₁.self_mem (K.ride₁.2.2.1 hz hjI hz3)))
  have hR' := hR
  unfold Sector.realizes at hR'
  rw [hr] at hR'
  exact ⟨fullTurn * n, h1,
    push_withLift P.good hr hl hR'.2.1 hR'.2.2.2.1 hR'.2.2.1 hm n, _, _, h2, h3⟩

end IGBlueprint.Lib.N28_2
