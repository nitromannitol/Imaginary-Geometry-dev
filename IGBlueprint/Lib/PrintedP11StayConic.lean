import IGBlueprint.Lib.PrintedP11StayMore
import IGBlueprint.Lib.PrintedP8dEvery
import IGBlueprint.Lib.PrintedP8dCharts
import IGBlueprint.Lib.N29_12FinFollow
import IGBlueprint.Lib.PrintedP11StayMoves
import IGBlueprint.Lib.N25_6FinLate

/-! IG IV Theorem 1.7 (ii) with a conical singularity at `0`: the line from `0` and a line from
another point stay together once they share a piece. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.PrintedP8d

/-- A ray does not approach a point of its window along its exit times. -/
theorem exits_not_tendsto {V : Window} {γ : Ray} (hf : Fine V γ) {q : ℂ} (hq : q ∈ points V) :
    ¬Tendsto (fun n => IGBlueprint.Lib.N25_6Fin.posAt V γ (Ray.endTime V γ n)) atTop (𝓝 q) := by
  intro h
  rw [← hf.cover, mem_iUnion] at hq
  obtain ⟨n₁, hn₁⟩ := hq
  have h1 : ∀ᶠ n in atTop, IGBlueprint.Lib.N25_6Fin.posAt V γ (Ray.endTime V γ n) ∈ points (exhauster V n₁) :=
    h.eventually_mem ((exhauster V n₁).isOpen.mem_nhds hn₁)
  obtain ⟨n, h2, h3⟩ := (h1.and (eventually_ge_atTop n₁)).exists
  have h4 : IGBlueprint.Lib.N25_6Fin.posAt V γ (Ray.endTime V γ n) = (γ n).η (Ray.endTime V γ n) :=
    (hf.walks.read le_rfl).2
  have h5 : (γ n).η (Ray.endTime V γ n) ∉ points (exhauster V n) := (hf.walks.cons n).1.1
  have h6 : points (exhauster V n₁) ⊆ points (exhauster V n) :=
    monotone_nat_of_le_succ (f := fun i => points (exhauster V i)) hf.walks.nested h3
  rw [h4] at h2
  exact h5 (h6 h2)

variable {Ω : Type} [MeasurableSpace Ω]

/-- Field with a conical singularity at `0`: the line from `0` and a line from `exp u`. -/
theorem merged_stay_conic_zero_off (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (θ : ℝ) (γ : Ω → Ray)
    (hl : HasLawOn P h b.law) (hr : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P, StayTogether (Passage.fromRay b.U 0 (γ x) p θ 0)
      (offGraph b p u v (h x)).passage := by
  have hoff : ∀ᵐ x ∂P, (offGraph b p u v (h x)).maximal b.U u := by
    have h1 := IGBlueprint.Lib.N29_12Fin.part_one frozen27_3 frozen27_5 IGBlueprint.n28_2
      hp hk hb v hu
    have h2 := h1.2
    rw [← hl.2] at h2
    filter_upwards [ae_of_ae_map hl.1 h2] with x hx
    exact hx.1.1
  filter_upwards [ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hp hk
      hb hr,
    P8d.conic_zero_off_rule_every b p u v hp hk hb h₀ hu P h θ γ hl hr, hoff] with x hf hrule hm
  obtain ⟨j, hrule⟩ := hrule
  obtain ⟨hcu', hconst, hrange, harc, hnl⟩ := hm
  set F := offGraph b p u v (h x) with hF
  set a := Passage.fromRay b.U 0 (γ x) p θ 0 with ha0
  have am : ∀ m : ℤ, IsPath (Passage.fromRay b.U 0 (γ x) p θ m) := fun m => hf.isPath
  have a0 : IsPath a := am 0
  set B : Passage := { F.passage with offset := -v + j * period p.q } with hBdef
  have hFc : Continuous F.pos := Complex.continuous_exp.comp hcu'
  have hBarc : ∀ q > (0 : ℝ), B.localArc q := fun q hq => harc q hq
  have hBpath : IsPath B := ⟨ordConnected_Ioi, hBarc⟩
  have haI : ∀ q q' : ℝ, q ≤ q' → q' ∈ a.I → q ∈ a.I := fun q q' h1 h2 => by
    obtain ⟨n, hn⟩ := h2
    exact ⟨n, h1.trans hn⟩
  have hV : around b.U 0 = b.U := IGBlueprint.Lib.N25_6Fin.around_zero _
  have hapos : ∀ r ∈ a.I, a.pos r = IGBlueprint.Lib.N25_6Fin.posAt (around b.U 0) (γ x) r := fun r hr => by
    rw [ha0, hf.pos_eq (p := p) (θ := θ) (j := 0) hr, add_zero]
  have hamem : ∀ r ∈ a.I, a.pos r ∈ points b.U \ {0} := fun r hr => by
    refine ⟨?_, ?_⟩
    · have h1 := hf.walks.pos_mem (t := r) hr
      rw [← hapos r hr] at h1
      rwa [hV] at h1
    · show Complex.exp _ + 0 ≠ 0
      rw [add_zero]
      exact Complex.exp_ne_zero _
  intro s t ⟨u₀, hu₀, v₀, hv₀, hsu, htv, he⟩
  have hv₀' : (0 : ℝ) < v₀ := hv₀
  set w := max t 0 with hw
  have hwv : w < v₀ := max_lt htv hv₀'
  have hw0 : 0 ≤ w := le_max_right _ _
  have hFclamp : ∀ m, F.passage.pos (max m 0) = F.passage.pos m := fun m => by
    show Complex.exp (F.u (max m 0)) = Complex.exp (F.u m)
    rcases le_total m 0 with h1 | h1
    · rw [max_eq_right h1, hconst 0 le_rfl, hconst m h1]
    · rw [max_eq_left h1]
  have he' : a.piece s u₀ = F.passage.piece w v₀ := by
    rw [he]
    exact piece_clamp hFclamp htv hv₀' hFc.continuousOn
  have hsI : s ∈ a.I := haI s u₀ hsu.le hu₀
  obtain ⟨ς, hς0, -, hfol⟩ : ∃ ς, ς s = w ∧ ς u₀ = v₀ ∧ Fol a.pos F.pos s u₀ ς := by
    refine fol_of_moves hsu hwv (a0.contIcc hsI hu₀) hFc.continuousOn ?_ ?_ he'
    · intro q q' _ hqq hq'
      exact LocArc.moves (locArc_of (a0.arc q (haI q u₀ (hqq.le.trans hq') hu₀))) hqq
    · intro q q' hq hqq _
      have hm0 : 0 < (q + q') / 2 := by linarith
      obtain ⟨d, hd, -, hi⟩ := locArc_of (hBarc _ hm0)
      have he0 : 0 < min d ((q' - q) / 2) := lt_min hd (by linarith)
      have hne : F.pos ((q + q') / 2) ≠ F.pos ((q + q') / 2 + min d ((q' - q) / 2)) := fun h1 => by
        have := hi (x₁ := (q + q') / 2) (x₂ := (q + q') / 2 + min d ((q' - q) / 2))
          ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith [min_le_left d ((q' - q) / 2)]⟩ h1
        linarith
      by_cases h1 : F.pos ((q + q') / 2) = F.pos q
      · exact ⟨(q + q') / 2 + min d ((q' - q) / 2),
          ⟨by linarith, by linarith [min_le_right d ((q' - q) / 2)]⟩,
          fun h2 => hne (h1.trans h2.symm)⟩
      · exact ⟨(q + q') / 2, ⟨by linarith, by linarith⟩, h1⟩
  set c := (s + u₀) / 2 with hc
  have hsc : s < c := by rw [hc]; linarith
  have hcu : c < u₀ := by rw [hc]; linarith
  have hςc : w < ς c := hς0 ▸ hfol.mono (left_mem_Icc.2 hsu.le) ⟨hsc.le, hcu.le⟩ hsc
  have hςpos : 0 < ς c := hw0.trans_lt hςc
  have hco : Co a.pos F.pos c (ς c) := ⟨u₀, hcu, ς, rfl, hfol.mono' hsc.le le_rfl⟩
  have hcI : c ∈ a.I := haI c u₀ hcu.le hu₀
  -- follow the common stretch
  have go : ∀ T ∈ a.I, u₀ ≤ T → ∃ σ : ℝ → ℝ, σ c = ς c ∧ Fol a.pos F.pos c T σ := by
    intro T hT huT
    refine IGBlueprint.Lib.N29_12Fin.follow (s := c) (t := ς c) (B := T) (a0.contIcc hcI hT) hFc
      (fun q hq => locArc_of (hBarc q (hςpos.trans_le hq))) ?_ ?_ hco
    · intro r hr
      exact hnl _ (hamem r (haI r T hr.2 hT))
    · intro q hq d hd heq hback
      have hqI := haI q T hq.2.le hT
      have hd0 : 0 < d := hςpos.trans hd
      obtain ⟨m, hm⟩ : ∃ m : ℤ, F.u d = deck m (Ray.logPath (around b.U 0) (γ x) q) := by
        have h1 : Complex.exp (F.u d) = Complex.exp (Ray.logPath (around b.U 0) (γ x) q) := by
          have h2 : a.pos q = Complex.exp (Ray.logPath (around b.U 0) (γ x) q) := by
            show Complex.exp (deck 0 _) + 0 = _
            simp [deck]
          rw [← h2]
          exact heq.symm
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
        refine ⟨m, ?_⟩
        rw [hm, deck]
        simp only [fullTurn]
        push_cast
        ring
      set A := Passage.fromRay b.U 0 (γ x) p θ m with hA
      have hpos : A.pos = a.pos := by
        funext r
        show Complex.exp (deck m _) + 0 = Complex.exp (deck 0 _) + 0
        have : ∀ (n : ℤ) (z : ℂ), Complex.exp (deck n z) = Complex.exp z := fun n z => by
          rw [deck, Complex.exp_add]
          have : Complex.exp (fullTurn * n * Complex.I) = 1 := by
            rw [show (fullTurn * n * Complex.I : ℂ) = n * (2 * π * Complex.I) by
              simp [fullTurn]; ring]
            exact Complex.exp_int_mul_two_pi_mul_I n
          rw [this, mul_one]
        rw [this, this]
      have hpair : A.pairedAt B q d :=
        ⟨(am m).arc q hqI, hBarc d hd0, by rw [hpos]; exact heq⟩
      have hin : A.sameIn B q d :=
        (sameIn_iff (am m) hBpath hqI hd0).2 (by rw [hpos]; exact hback)
      have hR := ((hrule m).1 q d hpair hm.symm).1 hin
      have hout := (sameOut_iff (am m) hBpath hqI hd0).1 (by
        obtain ⟨u', hu', v', hv', h1, h2, h3⟩ := hR.2
        exact ⟨u', hu', v', hv', h1, h2, h3.1⟩)
      rw [hpos] at hout
      exact hout
  -- the match up to a late time
  have fin : ∀ T ∈ a.I, u₀ ≤ T → ∀ σ : ℝ → ℝ, σ c = ς c → Fol a.pos F.pos c T σ →
      w < σ T ∧ a.piece s T = F.passage.piece t (σ T) := by
    intro T hT huT σ hσ hfσ
    have hcT : c < T := hcu.trans_le huT
    have hsT : s < T := hsc.trans hcT
    set τ : ℝ → ℝ := fun m => if m ≤ c then ς m else σ m with hτdef
    have e1 : EqOn τ ς (Icc s c) := fun m hm => if_pos hm.2
    have e2 : EqOn τ σ (Icc c T) := fun m hm => by
      rcases eq_or_lt_of_le hm.1 with rfl | h1
      · show (if c ≤ c then ς c else σ c) = σ c
        rw [if_pos le_rfl, hσ]
      · exact if_neg (not_le.2 h1)
    have hU : Icc s c ∪ Icc c T = Icc s T := Icc_union_Icc_eq_Icc hsc.le hcT.le
    have f1 := hfol.mono' le_rfl hcu.le
    have hτ : Fol a.pos F.pos s T τ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← hU]
        exact (f1.cont.congr e1).union_of_isClosed (hfσ.cont.congr e2) isClosed_Icc isClosed_Icc
      · rw [← hU]
        exact (f1.mono.congr e1.symm).union (hfσ.mono.congr e2.symm) (isGreatest_Icc hsc.le)
          (isLeast_Icc hcT.le)
      · intro m hm
        rcases le_total m c with h1 | h1
        · rw [e1 ⟨hm.1, h1⟩]; exact f1.pos m ⟨hm.1, h1⟩
        · rw [e2 ⟨h1, hm.2⟩]; exact hfσ.pos m ⟨h1, hm.2⟩
    have hτs : τ s = w := by rw [e1 ⟨le_rfl, hsc.le⟩, hς0]
    have hτT : τ T = σ T := e2 ⟨hcT.le, le_rfl⟩
    have hwT : w < σ T := by
      rw [← hτs, ← hτT]
      exact hτ.mono (left_mem_Icc.2 hsT.le) (right_mem_Icc.2 hsT.le) hsT
    refine ⟨hwT, ?_⟩
    have h3 : a.piece s T = F.passage.piece w (σ T) := by
      have := arc_of_fol hsT (a0.contIcc hsI hT) hFc.continuousOn hτ
      rw [hτs, hτT] at this
      exact this
    rw [h3]
    exact (piece_clamp hFclamp (lt_of_le_of_lt (le_max_left t 0) hwT) (hw0.trans_lt hwT)
      hFc.continuousOn).symm
  refine ⟨fun T hT => ?_, fun T _ => ?_⟩
  · have hT' : max T u₀ ∈ a.I := by
      rcases max_choice T u₀ with h1 | h1 <;> rw [h1] <;> assumption
    obtain ⟨σ, hσ, hfσ⟩ := go _ hT' (le_max_right _ _)
    obtain ⟨h1, h3⟩ := fin _ hT' (le_max_right _ _) σ hσ hfσ
    exact ⟨_, hT', σ (max T u₀), hw0.trans_lt h1, le_max_left _ _, hsu.trans_le (le_max_right _ _),
      lt_of_le_of_lt (le_max_left t 0) h1, h3⟩
  · -- the clock is unbounded on the other line
    by_contra hcon
    obtain ⟨n₀, hn₀⟩ : ∃ n, u₀ ≤ Ray.endTime (around b.U 0) (γ x) n := hu₀
    set Tn : ℕ → ℝ := fun n => Ray.endTime (around b.U 0) (γ x) (n + n₀) with hTn
    have mem : ∀ n, Tn n ∈ a.I := fun n => ⟨_, le_rfl⟩
    have le : ∀ n, u₀ ≤ Tn n := fun n =>
      hn₀.trans ((strictMono_nat_of_lt_succ hf.walks.strict).monotone (Nat.le_add_left n₀ n))
    choose σ hσ hfσ using fun n => go (Tn n) (mem n) (le n)
    set y : ℕ → ℝ := fun n => σ n (Tn n) with hy
    have hbound : ∀ n, y n < T := fun n => by
      by_contra h1
      obtain ⟨h2, h3⟩ := fin _ (mem n) (le n) (σ n) (hσ n) (hfσ n)
      exact hcon ⟨_, mem n, σ n (Tn n), hw0.trans_lt h2, not_lt.1 h1, hsu.trans_le (le n),
        lt_of_le_of_lt (le_max_left t 0) h2, h3⟩
    have hmono : Monotone y := monotone_nat_of_le_succ fun n => by
      have hlt : Tn n < Tn (n + 1) := by
        have := hf.walks.strict (n + n₀)
        simpa only [hTn, Nat.add_right_comm] using this
      have e := IGBlueprint.Lib.N29_12Fin.fol_eqOn (x := a.pos) (y := F.pos) (s := c)
        (u := Tn n) (σ := σ n) (τ := σ (n + 1))
        (fun q hq => locArc_of (hBarc q (hςpos.trans_le (hσ n ▸ hq)))) (hfσ n)
        ((hfσ (n + 1)).mono' le_rfl hlt.le) (by rw [hσ, hσ]) ⟨hcu.le.trans (le n), le_rfl⟩
      show σ n (Tn n) ≤ σ (n + 1) (Tn (n + 1))
      rw [e]
      exact (hfσ (n + 1)).mono.monotoneOn ⟨hcu.le.trans (le n), hlt.le⟩
        (right_mem_Icc.2 (hcu.le.trans (le (n + 1)))) hlt.le
    have hbdd : BddAbove (range y) := ⟨T, by rintro _ ⟨n, rfl⟩; exact (hbound n).le⟩
    have hlim : Tendsto y atTop (𝓝 (⨆ n, y n)) := tendsto_atTop_ciSup hmono hbdd
    have hq : F.pos (⨆ n, y n) ∈ points b.U := (hrange ⟨_, rfl⟩).1
    refine exits_not_tendsto hf (q := F.pos (⨆ n, y n)) (by rw [hV]; exact hq) ?_
    rw [← tendsto_add_atTop_iff_nat n₀]
    refine ((hFc.tendsto _).comp hlim).congr fun n => ?_
    show F.pos (σ n (Tn n)) = IGBlueprint.Lib.N25_6Fin.posAt (around b.U 0) (γ x) (Tn n)
    rw [(hfσ n).pos (Tn n) ⟨hcu.le.trans (le n), le_rfl⟩, hapos _ (mem n)]

end IGBlueprint.PrintedIV
