import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N56_9FinArm

/-!
# Node 56.9: the stopped arm is the image of the bank up to the stop set

`arm_eq`: the stopped arm is `(c.through S).map (coverIn u)` for the bank `c` and the stop set `S`. `armStep`: the step `ArmStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_9Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (phr phr_zero phr_one phr_mem monotone_phr continuous_phr run_phr)

local notation "𝕀" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {K : ℝ} {w : Word} {u : ℂ} {g : HField} {s : Side} {e : Side} {n : ℤ}

theorem firstTime_mem_I (c : Curve) (A : Set Sph) : c.firstTime A ∈ 𝕀 := by
  have hb : BddBelow (insert (1 : ℝ) {t ∈ 𝕀 | c.run t ∈ A}) := ⟨0, by
    rintro t (rfl | ht)
    · exact zero_le_one
    · exact ht.1.1⟩
  refine ⟨le_csInf ⟨1, mem_insert _ _⟩ ?_, csInf_le hb (mem_insert _ _)⟩
  rintro t (rfl | ht)
  · exact zero_le_one
  · exact ht.1.1

theorem ban_of (hZ : properShape K w u g (geometricBanks K w u g)) (hu : u ∈ H) (s : Side) : Ban u (geometricBanks K w u g s) := by
  obtain ⟨h1, h2, -, -, h3⟩ := hZ
  have h4 := (h3.1.1.1 s).2
  refine ⟨h4.1.trans h2, h4.2.trans h1.2.1, ?_⟩
  refine (IGBlueprint.Lib.N59_2Fin.continuous_diskToHalf u hu).comp_continuousOn (h3.2.1.mono ?_)
  intro x hx
  exact Or.inr (by cases s; exacts [Or.inl hx, Or.inr hx])

/-- **The stopped arm** is the image of the bank up to its first visit of the stop set. -/
theorem arm_eq (hu : u ∈ H) (h : Ban u (geometricBanks K w u g s)) (hl : stoppingLaw K w u g) :
    stoppedArm K w u g s =
      ((geometricBanks K w u g s).through (stopSet w s.opp (s.select 0 (-1)) u)).map (coverIn u) := by
  set S := stopSet w s.opp (s.select 0 (-1)) u with hS
  set c := geometricBanks K w u g s with hc
  set p := img _ c h.cont with hp
  have hL := h.clock_pos hu
  obtain ⟨ha, hmin, -⟩ := hl s
  set a := matchingAccess K w u g s with ha'
  obtain ⟨hm, hsh, t, ht, hv, hlap, hpart⟩ := ha
  have htI : t ∈ 𝕀 := ⟨ht.1.le, ht.2.le⟩
  have htS : c.run t ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [← hv, hm.2.2.2.1]; exact ⟨_, ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩, rfl⟩
    · rw [← hsh]; exact hlap
  have hle : ∀ t' ∈ 𝕀, c.run t' ∈ S → a.time ≤ phr p t' := fun t' h1 h2 => by
    have h3 : t' ≠ 0 := fun h0 => zero_nmem hu (by rw [h0, show c.run 0 = pt 0 from h.start] at h2; exact h2)
    have h4 : t' ≠ 1 := fun h0 => pole_nmem hu (by rw [h0, show c.run 1 = pole from h.finish] at h2; exact h2)
    obtain ⟨b, hb, hbt⟩ := exists_cand hu h ⟨h1.1.lt_of_ne h3.symm, h1.2.lt_of_ne h4⟩ h2
    exact (hmin.2 ⟨b, hb, rfl⟩).trans_eq hbt
  have hX : stoppedBank K w u g s = Curve.ofRaw p := map_img h.cont
  have hXL : 0 < N1_1.Lc (stoppedBank K w u g s) := by rw [hX]; exact StrongMarkov.Lc_ofRaw_pos hL
  have hat : phr p t = a.time := part_mid ⟨hm.2.1.1.le, hm.2.1.2.le⟩ (phr_mem p t) (hle t htI htS) le_rfl hXL
    (hpart.trans (img_part h.cont hL htI).symm)
  -- the first visit
  set τ := c.firstTime S with hτ
  have hτI : τ ∈ 𝕀 := firstTime_mem_I c S
  have hb : BddBelow (insert (1 : ℝ) {t ∈ 𝕀 | c.run t ∈ S}) := ⟨0, by
    rintro t (rfl | ht)
    · exact zero_le_one
    · exact ht.1.1⟩
  have h1 : τ ≤ t := csInf_le hb (Or.inr ⟨htI, htS⟩)
  have h2 : a.time ≤ phr p τ := by
    have hcl : IsClosed {y : ℝ | a.time ≤ phr p y} := isClosed_le continuous_const (continuous_phr p)
    refine hcl.closure_subset_iff.2 ?_ (csInf_mem_closure ⟨1, mem_insert _ _⟩ hb)
    rintro y (rfl | hy)
    · show a.time ≤ phr p 1; rw [phr_one hL]; exact hm.2.1.2.le
    · exact hle y hy.1 hy.2
  have h3 : phr p τ = a.time := le_antisymm (hat ▸ monotone_phr p h1) h2
  show (stoppedBank K w u g s).part 0 a.time = (c.part 0 τ).map (coverIn u)
  rw [← h3]
  exact img_part h.cont hL hτI

/-! ### The stop set is a countable union of closed sets -/

theorem real_ne (h : (0 : ℝ) ∉ Ioo (n : ℝ) (n + 1)) {v : Sph} (hv : v ∈ stopSet w e n u) :
    v ∈ pt '' {z : ℂ | z.re ≠ 0} := by
  have h1 : (value v).re ≠ 0 := fun h0 => h (by
    have := hv.2
    unfold lapOf coverLap at this
    rwa [h0, mul_zero, div_zero] at this)
  induction v using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z => exact ⟨z, h1, rfl⟩

theorem real_front (x : ℝ) : realPt x ∈ frontier half := by
  have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)
  rw [ho.frontier_eq]
  exact ⟨N4_5.pt_mem_closure_half (by simp), fun h => by
    have := N17_2Chart.mem_half.1 h
    simp at this⟩

theorem zero_nIoo (n : ℤ) : (0 : ℝ) ∉ Ioo (n : ℝ) (n + 1) := fun h => by
  have h1 : n < 0 := by exact_mod_cast h.1
  have h2 : 0 < n + 1 := by exact_mod_cast h.2
  omega

theorem stopSet_sigma (hu : u ∈ H) (w : Word) (e : Side) (n : ℤ) :
    ∃ C : ℕ → Set Sph, (∀ i, IsClosed (C i)) ∧ stopSet w e n u = ⋃ i, C i := by
  set O : Set Sph := pt '' {z : ℂ | z.re ≠ 0}
  have hO : IsOpen O := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ne_fun Complex.continuous_re continuous_const)
  have hF : ContinuousOn (coverIn u) O := by
    rintro _ ⟨z, hz, rfl⟩
    refine (coverIn_at hu fun h0 => hz ?_).continuousWithinAt
    rw [show z = 0 from OnePoint.coe_injective h0]; rfl
  have hlap : ContinuousOn lapOf O := by
    rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun v : Sph => (value v).re) (pt z) :=
      Complex.continuous_re.continuousAt.comp (N1_1.continuousAt_value z)
    refine continuousAt_const.div (continuousAt_const.mul h1) (mul_ne_zero ?_ hz)
    unfold fullTurn; positivity
  set G : Set Sph := pt '' {z : ℂ | 0 < e.sign * z.re ∧ z.re ∉ w.breaks}
  have hG : IsOpen G := by
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    exact (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).inter
      ((w.breaks.finite_toSet.isClosed.isOpen_compl).preimage Complex.continuous_re)
  have hB : realPt '' (e.ray \ w.breaks) = frontier half ∩ G := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      refine ⟨real_front x, (x : ℂ), ⟨?_, ?_⟩, rfl⟩
      · show 0 < e.sign * (x : ℂ).re; rw [Complex.ofReal_re]; exact h1
      · rw [Complex.ofReal_re]; exact h2
    · rintro q ⟨h1, z, ⟨h2, h3⟩, rfl⟩
      rcases N17_2Far.frontier_half_cases h1 with h | ⟨r, h⟩
      · exact absurd h (OnePoint.coe_ne_infty _)
      · have hz : z = (r : ℂ) := OnePoint.coe_injective h
        rw [hz, Complex.ofReal_re] at h2 h3
        exact ⟨r, ⟨h2, h3⟩, h.symm⟩
  obtain ⟨C, hC, hCe⟩ := continuousOn_iff_isClosed.1 hF (frontier half) isClosed_frontier
  have h1 : IsOpen (O ∩ coverIn u ⁻¹' G) := hF.isOpen_inter_preimage hO hG
  have h2 : IsOpen (O ∩ lapOf ⁻¹' Ioo (n : ℝ) (n + 1)) := hlap.isOpen_inter_preimage hO isOpen_Ioo
  obtain ⟨D, hD, -, hDe, -⟩ := (h1.inter h2).exists_iUnion_isClosed
  refine ⟨fun i => C ∩ D i, fun i => hC.inter (hD i), ?_⟩
  rw [← inter_iUnion, hDe]
  ext v
  constructor
  · intro hv
    have hvO := real_ne (zero_nIoo n) hv
    have h3 : coverIn u v ∈ frontier half ∩ G := hB ▸ hv.1
    exact ⟨((Set.ext_iff.1 hCe v).1 ⟨h3.1, hvO⟩).1, ⟨hvO, h3.2⟩, hvO, hv.2⟩
  · rintro ⟨h3, ⟨h4, h5⟩, -, h6⟩
    refine ⟨?_, h6⟩
    rw [hB]
    exact ⟨((Set.ext_iff.1 hCe v).2 ⟨h3, h4⟩).1, h5⟩

theorem measurable_firstTime_sigma {S : Set Sph} {C : ℕ → Set Sph} (hC : ∀ i, IsClosed (C i)) (hS : S = ⋃ i, C i) :
    Measurable fun c : Curve => c.firstTime S := by
  have e : (fun c : Curve => c.firstTime S) = fun c => ⨅ i, c.firstTime (C i) := by
    funext c
    have hb : ∀ A : Set Sph, BddBelow (insert (1 : ℝ) {t ∈ 𝕀 | c.run t ∈ A}) := fun A => ⟨0, by
      rintro t (rfl | ht)
      · exact zero_le_one
      · exact ht.1.1⟩
    have hb' : BddBelow (range fun i => c.firstTime (C i)) := ⟨0, by
      rintro _ ⟨i, rfl⟩; exact (firstTime_mem_I c (C i)).1⟩
    refine le_antisymm (le_ciInf fun i => ?_) (le_csInf ⟨1, mem_insert _ _⟩ ?_)
    · refine csInf_le_csInf (hb S) ⟨1, mem_insert _ _⟩ (insert_subset_insert fun t ht => ⟨ht.1, ?_⟩)
      rw [hS]; exact mem_iUnion.2 ⟨i, ht.2⟩
    · rintro t (rfl | ⟨h1, h2⟩)
      · exact (ciInf_le hb' 0).trans (firstTime_mem_I c (C 0)).2
      · rw [hS] at h2
        obtain ⟨i, hi⟩ := mem_iUnion.1 h2
        exact (ciInf_le hb' i).trans (csInf_le (hb _) (Or.inr ⟨h1, hi⟩))
  rw [e]
  exact Measurable.iInf fun i => N37_3.measurable_firstTime (hC i)

theorem armStep : ArmStep := by
  intro K w u hu hm hZ hl s
  obtain ⟨C, hC, hS⟩ := stopSet_sigma hu w s.opp (s.select 0 (-1))
  have h1 : Measurable fun c : Curve => c.through (stopSet w s.opp (s.select 0 (-1)) u) :=
    N1_1.measurable_part_of (measurable_firstTime_sigma hC hS)
  have h2 : AEMeasurable (fun g => geometricBanks K w u g s) (w.field K) := (measurable_pi_apply s).comp_aemeasurable hm
  have h3 := aem_map (F := coverIn u) (P := w.field K) (measurable_coverIn hu) (h1.comp_aemeasurable h2) (by
    filter_upwards [hZ] with g h
    refine (ban_of h hu s).cont.mono ?_
    have hI := firstTime_mem_I (geometricBanks K w u g s) (stopSet w s.opp (s.select 0 (-1)) u)
    show ((geometricBanks K w u g s).part 0 _).trace ⊆ _
    rw [N15_1.trace_part _ le_rfl hI.1 hI.2]
    exact image_mono (Icc_subset_Icc_right hI.2))
  refine h3.congr ?_
  filter_upwards [hZ, hl] with g h h'
  exact (arm_eq hu (ban_of h hu s) h').symm

end IGBlueprint.Lib.N56_9Fin
