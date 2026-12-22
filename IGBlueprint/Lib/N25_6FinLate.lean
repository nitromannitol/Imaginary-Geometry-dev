import IGBlueprint.WallArrivalData
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N25_6FinCont
import IGBlueprint.Lib.N15_1Screen

/-!
# Node 25.6: late times of a maximal ray, and landing in a collar

The live times of a maximal ray form an open interval, its log path is continuous there, and
`Ray.lands` is convergence along late times. A ray whose late positions are read by a continuous
inverse of a collar chart lands in that collar with one integer branch (`exists_lands`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint

variable {V : Window} {γ : Ray}

/-- The live times. -/
def Alive (V : Window) (γ : Ray) : Set ℝ := {t | Ray.live V γ t}

/-- The position on the ray's own clock. -/
def posAt (V : Window) (γ : Ray) (t : ℝ) : ℂ := (Ray.atClock V γ t).η t

theorem continuous_of_min {α : Type*} [TopologicalSpace α] {f : ℝ → α} {T : ℝ}
    (hf : ContinuousOn f (Iic T)) (h : ∀ t, f t = f (min T t)) : Continuous f := by
  have : f = f ∘ fun t => min T t := funext h
  rw [this]
  exact hf.comp_continuous (by fun_prop) fun t => mem_Iic.2 (min_le_left _ _)

namespace Walks

theorem frozen (h : Walks V γ) (n : ℕ) : (γ n).absolute (Ray.endTime V γ n) = γ n :=
  (h.cons n).1.2.2

theorem continuous_U (h : Walks V γ) (n : ℕ) : Continuous (γ n).U :=
  continuous_of_min (h.geo n).2.1 fun t =>
    (congrFun (congrArg PlaneRay.U (h.frozen n)) t).symm

theorem continuous_η (h : Walks V γ) (n : ℕ) : Continuous (γ n).η :=
  continuous_of_min (h.geo n).2.2.1 fun t =>
    (congrFun (congrArg PlaneRay.η (h.frozen n)) t).symm

theorem past (h : Walks V γ) {i j : ℕ} (hij : i ≤ j) :
    Ray.endTime V γ i ≤ Ray.endTime V γ j ∧ EqOn (γ i).η (γ j).η (Iic (Ray.endTime V γ i)) :=
  N30_1ClockConsistency.past_of_consistent h.nested h.cons hij

theorem strict (h : Walks V γ) (n : ℕ) : Ray.endTime V γ n < Ray.endTime V γ (n+1) := by
  obtain ⟨h1, h2⟩ := h.past n.le_succ
  refine h1.lt_of_ne fun he => ?_
  have h3 := h.nestedCl n (h.atExit n)
  rw [h2 (mem_Iic.2 le_rfl), he] at h3
  exact (h.cons (n+1)).1.1 h3

theorem tipLog_succ (h : Walks V γ) {i : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime V γ i) :
    (γ i).tipLog t = (γ (i+1)).tipLog t := by
  set τ := (γ (i+1)).exitTime (exhauster V i)
  have he : (γ (i+1)).absolute τ = γ i := (h.cons i).2
  have hτ : Ray.endTime V γ i ≤ τ := by
    by_contra! hlt
    have h1 := (h.cons i).1.2.1 τ hlt
    have h2 : ∀ u, (γ i).η u = (γ (i+1)).η (min τ u) := fun u =>
      (congrArg (fun a : PlaneRay => a.η u) he).symm
    apply (h.cons i).1.1
    change (γ i).η (Ray.endTime V γ i) ∈ _
    rw [h2, min_eq_left hlt.le, ← min_self τ, ← h2]
    exact h1
  rw [← he]
  exact N29_1.tipLog_absolute (ht.trans hτ)

theorem tipLog_read (h : Walks V γ) {i n : ℕ} (hin : i ≤ n) {t : ℝ} (ht : t ≤ Ray.endTime V γ i) :
    (γ i).tipLog t = (γ n).tipLog t := by
  induction n, hin using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ih.trans (h.tipLog_succ (ht.trans (h.past hn).1))

theorem read (h : Walks V γ) {n : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime V γ n) :
    Ray.logPath V γ t = (γ n).tipLog t ∧ posAt V γ t = (γ n).η t := by
  set i := sInf {n | t ≤ Ray.endTime V γ n}
  have hi : t ≤ Ray.endTime V γ i := N30_1SelectedCut.selected_level_live ⟨n, ht⟩
  have hin : i ≤ n := Nat.sInf_le ht
  constructor
  · show ((γ i).absolute t).tipLog t = _
    rw [N29_1.tipLog_absolute le_rfl, h.tipLog_read hin hi]
  · show (γ i).η (min t t) = _
    rw [min_self, (h.past hin).2 hi]

theorem level (h : Walks V γ) {t : ℝ} (ht : t ∈ Alive V γ) :
    ∃ n, t < Ray.endTime V γ n := by
  obtain ⟨n, hn⟩ := ht
  exact ⟨n+1, hn.trans_lt (h.strict n)⟩

theorem continuousAt_pos (h : Walks V γ) {t : ℝ} (ht : t ∈ Alive V γ) :
    ContinuousAt (posAt V γ) t := by
  obtain ⟨n, hn⟩ := h.level ht
  refine (h.continuous_η n).continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds hn] with s hs
  exact ((h.read (le_of_lt hs)).2).symm

theorem continuousAt_logPath (h : Walks V γ) {t : ℝ} (ht : t ∈ Alive V γ) (hne : posAt V γ t ≠ 0) :
    ContinuousAt (Ray.logPath V γ) t := by
  obtain ⟨n, hn⟩ := h.level ht
  rw [(h.read hn.le).2] at hne
  refine (continuousAt_tipLog (h.continuous_U n) (h.continuous_η n) hn (h.geo n) hne).congr ?_
  filter_upwards [Iio_mem_nhds hn] with s hs
  exact ((h.read (le_of_lt hs)).1).symm

theorem exp_logPath (h : Walks V γ) {t : ℝ} (ht : t ∈ Alive V γ) (hne : posAt V γ t ≠ 0) :
    Complex.exp (Ray.logPath V γ t) = posAt V γ t := by
  obtain ⟨n, hn⟩ := h.level ht
  obtain ⟨h1, h2⟩ := h.read hn.le
  rw [h2] at hne ⊢
  rw [h1]
  exact N29_1.exp_tipLog ((h.geo n).2.2.2 t hn.le).2.1 hne

theorem pos_mem (h : Walks V γ) {t : ℝ} (ht : t ∈ Alive V γ) : posAt V γ t ∈ points V :=
  h.inside_at ht le_rfl

end Walks

theorem ordConnected_alive : (Alive V γ).OrdConnected :=
  ⟨fun _ _ _ hy _ ht => by obtain ⟨n, hn⟩ := hy; exact ⟨n, ht.2.trans hn⟩⟩

theorem endTime_alive (n : ℕ) : Ray.endTime V γ n ∈ Alive V γ := ⟨n, le_rfl⟩

theorem late_mem {I : Set ℝ} {s : ℝ} (hs : s ∈ I) : I ∩ Ioi s ∈ late I :=
  mem_iInf_of_mem s (mem_iInf_of_mem hs (mem_principal_self _))

/-- `Ray.lands` is convergence on the sphere along late times. -/
theorem tendsto_of_lands {U : Window} {z : ℂ} {γ : Ray} {q : Sph} (h : Ray.lands U z γ q) :
    Tendsto (fun t => pt (posAt (around U z) γ t + z)) (late (Alive (around U z) γ)) (𝓝 q) := by
  intro O hO
  obtain ⟨O', hO'O, hO', hq⟩ := mem_nhds_iff.1 hO
  obtain ⟨ε, hε, hb⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ u : Sph, sdist u q < ε → u ∈ O' := by
    rcases (O'ᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun u _ => by
        by_contra hu
        exact (he ▸ (show u ∈ O'ᶜ from hu) : u ∈ (∅ : Set Sph))⟩
    · obtain ⟨u, hu, hmin⟩ := hO'.isClosed_compl.isCompact.exists_isMinOn hne
        (N19_2.continuous_sdist_left q).continuousOn
      refine ⟨sdist u q, IGBlueprint.Lib.N15_1.sdist_pos fun he => hu (he ▸ hq), fun v hv => ?_⟩
      by_contra hv'
      exact absurd (hmin (show v ∈ O'ᶜ from hv')) (not_le.2 hv)
  obtain ⟨i, hi⟩ := h ε hε
  rw [mem_map]
  filter_upwards [late_mem (endTime_alive (V := around U z) (γ := γ) i)] with t ht
  exact hO'O (hb _ (hi t ht.1 ht.2))

theorem lands_of_tendsto {U : Window} {z : ℂ} {γ : Ray} {q : Sph}
    (h : Tendsto (fun t => pt (posAt (around U z) γ t + z)) (late (Alive (around U z) γ)) (𝓝 q)) :
    Ray.lands U z γ q := by
  intro ε hε
  have h1 : Tendsto (fun t => sdist (pt (posAt (around U z) γ t + z)) q)
      (late (Alive (around U z) γ)) (𝓝 0) := by
    have := ((N19_2.continuous_sdist_left q).tendsto q).comp h
    rwa [CurveBorel.sdist_self] at this
  have h2 := h1.eventually (Iio_mem_nhds hε)
  unfold late at h2
  rw [Filter.Eventually, mem_biInf_of_directed] at h2
  · obtain ⟨s, ⟨n, hn⟩, h3⟩ := h2
    refine ⟨n, fun t ht hlt => ?_⟩
    exact h3 ⟨ht, hn.trans_lt hlt⟩
  · rintro s hs t ht
    rcases le_total s t with hst | hst
    · exact ⟨t, ht, principal_mono.2 fun u hu => ⟨hu.1, hst.trans_lt hu.2⟩, le_rfl⟩
    · exact ⟨s, hs, le_rfl, principal_mono.2 fun u hu => ⟨hu.1, hst.trans_lt hu.2⟩⟩
  · exact ⟨_, endTime_alive 0⟩

/-- Two continuous arguments of one path differ by a fixed multiple of a full turn. -/
theorem exists_deck {S : Set ℝ} (hS : IsPreconnected S) {a b : ℝ → ℝ} {P : ℝ → ℂ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (haP : ∀ t ∈ S, ArgOf (a t) (P t))
    (hbP : ∀ t ∈ S, ArgOf (b t) (P t)) : ∃ j : ℤ, ∀ t ∈ S, a t + fullTurn * j = b t := by
  have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hd : IsDiscrete (range ((↑) : ℤ → ℝ)) := by
    rw [isDiscrete_iff_discreteTopology]
    exact (Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding).discreteTopology
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hS.eqOn_const_of_mapsTo hd (f := fun t => (b t - a t) / fullTurn)
    ((hb.sub ha).div_const _) (by
      intro t ht
      obtain ⟨h0, h1⟩ := haP t ht
      obtain ⟨-, h2⟩ := hbP t ht
      have hn : (‖P t‖ : ℂ) ≠ 0 := by simpa using h0
      have h3 : cis (b t) = cis (a t) := mul_left_cancel₀ hn (h2.symm.trans h1)
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
      refine ⟨n, ?_⟩
      have h4 := congrArg Complex.im hn
      simp at h4
      show (n : ℝ) = (b t - a t) / fullTurn
      rw [eq_div_iff hT.ne', h4]; unfold fullTurn; ring) (range_nonempty _)
  refine ⟨j, fun t ht => ?_⟩
  have := hj ht
  simp only [Function.const_apply] at this
  rw [div_eq_iff hT.ne'] at this
  linarith

theorem around_zero (V : Window) : around V 0 = V := by
  unfold around
  split_ifs with h
  · exact h.symm
  · apply SetLike.coe_injective
    simp only [add_zero]
    exact V.isOpen.interior_eq

/-- **Landing in a collar.** -/
theorem exists_lands (h : Walks V γ) {W : WallCollar} {p : Seed}
    (hbr : ContinuousOn W.branch (halfDisk W.r))
    (hbA : ∀ z ∈ halfDisk W.r, ArgOf (W.branch z) (W.f z)) (hinj : InjOn W.f (halfDisk W.r))
    {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ (points V)) {x : ℝ} (hx : x ∈ Ioo (-W.r) W.r)
    (hS : ∀ᶠ t in late (Alive V γ), ψ (posAt V γ t) ∈ halfDisk W.r ∧
      W.f (ψ (posAt V γ t)) = posAt V γ t)
    (hlim : Tendsto (fun t => ψ (posAt V γ t)) (late (Alive V γ)) (𝓝 (x : ℂ)))
    (hw : ∃ w ∈ frontier (onSphere V), Ray.lands V 0 γ w) : ∃ j, W.lands V p γ j x := by
  obtain ⟨T₀, hT₀, hT⟩ : ∃ T₀ ∈ Alive V γ, ∀ t ∈ Alive V γ ∩ Ioi T₀,
      ψ (posAt V γ t) ∈ halfDisk W.r ∧ W.f (ψ (posAt V γ t)) = posAt V γ t := by
    unfold late at hS
    rw [Filter.Eventually, mem_biInf_of_directed] at hS
    · obtain ⟨s, hs, h3⟩ := hS
      exact ⟨s, hs, fun t ht => h3 ht⟩
    · rintro s hs t ht
      rcases le_total s t with hst | hst
      · exact ⟨t, ht, principal_mono.2 fun u hu => ⟨hu.1, hst.trans_lt hu.2⟩, le_rfl⟩
      · exact ⟨s, hs, le_rfl, principal_mono.2 fun u hu => ⟨hu.1, hst.trans_lt hu.2⟩⟩
    · exact ⟨_, endTime_alive 0⟩
  set S := Alive V γ ∩ Ioi T₀
  have hSl : S ∈ late (Alive V γ) := late_mem hT₀
  have hne : ∀ t ∈ S, posAt V γ t ≠ 0 := fun t ht => by
    have := (hbA _ (hT t ht).1).1
    rwa [(hT t ht).2] at this
  have hinv : ∀ t ∈ S, W.inv (posAt V γ t) = ψ (posAt V γ t) := fun t ht => by
    have hs : ∃ z, z ∈ halfDisk W.r ∧ W.f z = posAt V γ t := ⟨_, hT t ht⟩
    have h1 : W.inv (posAt V γ t) ∈ halfDisk W.r ∧ W.f (W.inv (posAt V γ t)) = posAt V γ t :=
      Classical.epsilon_spec hs
    exact hinj h1.1 (hT t ht).1 (h1.2.trans (hT t ht).2.symm)
  obtain ⟨j, hj⟩ := exists_deck (S := S) (ordConnected_alive.inter ordConnected_Ioi).isPreconnected
    (a := fun t => (Ray.logPath V γ t).im) (b := fun t => W.branch (ψ (posAt V γ t)))
    (P := posAt V γ)
    (fun t ht => (Complex.continuous_im.continuousAt.comp
      (h.continuousAt_logPath ht.1 (hne t ht))).continuousWithinAt)
    (hbr.comp (hψ.comp (fun t ht => (h.continuousAt_pos ht.1).continuousWithinAt)
      fun t ht => h.pos_mem ht.1) fun t ht => (hT t ht).1)
    (fun t ht => by
      refine ⟨hne t ht, ?_⟩
      have h1 := h.exp_logPath ht.1 (hne t ht)
      have h2 : ‖posAt V γ t‖ = Real.exp (Ray.logPath V γ t).re := by
        rw [← h1, Complex.norm_exp]
      rw [h2, ← h1]
      unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im])
    (fun t ht => by
      have := hbA _ (hT t ht).1
      rwa [(hT t ht).2] at this)
  have hpos : ∀ t ∈ S, (W.arm V p γ j).pos t = ψ (posAt V γ t) := by
    intro t ht
    have hexp : Complex.exp (deck j (Ray.logPath V γ t)) = posAt V γ t := by
      unfold deck
      rw [Complex.exp_add, h.exp_logPath ht.1 (hne t ht)]
      have : Complex.exp (fullTurn * j * Complex.I) = 1 := by
        rw [Complex.exp_eq_one_iff]
        exact ⟨j, by unfold fullTurn; push_cast; ring⟩
      rw [this, mul_one]
    show W.inv (Complex.exp ((deck j ∘ Ray.logPath (around V 0) γ) t) + 0) = _
    rw [around_zero, add_zero, Function.comp_apply, hexp, hinv t ht]
  have hI : (W.arm V p γ j).I = Alive V γ := by
    show {t | Ray.live (around V 0) γ t} = _
    rw [around_zero]; rfl
  refine ⟨j, hx, hw, ?_, ?_⟩
  · rw [hI]
    refine hlim.congr' ?_
    filter_upwards [hSl] with t ht
    exact (hpos t ht).symm
  · rw [hI]
    filter_upwards [hSl] with t ht
    refine ⟨⟨ψ (posAt V γ t), (hT t ht).1, ?_⟩, ?_⟩
    · rw [(hT t ht).2]
      show _ = (Ray.atClock (around V 0) γ t).η t + 0
      rw [around_zero, add_zero]; rfl
    · rw [hpos t ht, ← hj t ht, around_zero]
      unfold deck
      simp

end IGBlueprint.Lib.N25_6Fin
