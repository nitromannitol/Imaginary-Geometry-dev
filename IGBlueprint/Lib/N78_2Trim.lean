import IGBlueprint.S78AnnulusData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window

/-! Node 78.2: a ribbon in the strip is exhausted by ribbons whose inner disks stay away from the part of the far
edge outside the receiver, and whose flanks lie on the base and the receiver. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open IGBlueprint IGBlueprint.AnnularCut

namespace IGBlueprint.Lib.N78_2Trim

/-- A bounded part of the plane at distance more than `1/(n+1)` from `K`. -/
def coreSet (K : Set ℂ) (n : ℕ) : Region :=
  pt '' (ball (0 : ℂ) (n + 1) ∩ (cthickening (1 / ((n : ℝ) + 1)) K)ᶜ)

theorem isOpen_coreSet (K : Set ℂ) (n : ℕ) : IsOpen (coreSet K n) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ball.inter isClosed_cthickening.isOpen_compl)

theorem coreSet_mono (K : Set ℂ) {n m : ℕ} (h : n ≤ m) : coreSet K n ⊆ coreSet K m := by
  apply image_mono
  refine inter_subset_inter (ball_subset_ball (by gcongr)) (compl_subset_compl.2 (cthickening_mono ?_ _))
  gcongr

theorem closure_coreSet (K : Set ℂ) (n : ℕ) :
    closure (coreSet K n) ⊆ pt '' (closedBall (0 : ℂ) (n + 1) ∩ (thickening (1 / ((n : ℝ) + 1)) K)ᶜ) := by
  apply closure_minimal
  · apply image_mono
    exact inter_subset_inter ball_subset_closedBall (compl_subset_compl.2 (thickening_subset_cthickening _ _))
  · exact (((isCompact_closedBall _ _).inter_right isOpen_thickening.isClosed_compl).image
      OnePoint.continuous_coe).isClosed

theorem exists_coreSet {K : Set ℂ} (hK : IsClosed K) {T : Set Sph} (hT : IsCompact T)
    (h : ∀ x ∈ T, ∃ z, x = pt z ∧ z ∉ K) : ∃ n0 : ℕ, ∀ n, n0 ≤ n → T ⊆ coreSet K n := by
  have hr : T ⊆ range ((↑) : ℂ → OnePoint ℂ) := fun x hx => by
    obtain ⟨z, hz, -⟩ := h x hx
    exact ⟨z, hz.symm⟩
  have hT' : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' T) :=
    OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hT hr
  have hd : Disjoint (((↑) : ℂ → OnePoint ℂ) ⁻¹' T) K := by
    refine disjoint_left.2 fun z hz hzK => ?_
    obtain ⟨w, hw, hwK⟩ := h _ hz
    obtain rfl : z = w := OnePoint.coe_injective hw
    exact hwK hzK
  obtain ⟨δ, hδ, hdis⟩ := hd.exists_cthickenings hT' hK
  obtain ⟨r, hr'⟩ := hT'.isBounded.subset_ball (0 : ℂ)
  obtain ⟨n0, hn0⟩ := exists_nat_gt (max r (1 / δ))
  refine ⟨n0, fun n hn x hx => ?_⟩
  obtain ⟨z, rfl⟩ := hr hx
  have hn' : (n0 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨z, ⟨?_, fun hz => ?_⟩, rfl⟩
  · refine ball_subset_ball ?_ (hr' hx)
    linarith [le_max_left r (1 / δ)]
  · have h1 : 1 / δ < (n : ℝ) + 1 := by linarith [le_max_right r (1 / δ)]
    have h2 : 1 / ((n : ℝ) + 1) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at h1
      linarith
    exact disjoint_left.1 hdis (self_subset_cthickening (((↑) : ℂ → OnePoint ℂ) ⁻¹' T) hx)
      (cthickening_mono h2 _ hz)

variable (I : AnnularCut) (s : Bool)

/-- The closure of the part of the far edge outside the receiver, seen in the plane. -/
def gapSet : Set ℂ := pt ⁻¹' closure (I.oneEdge \ I.receive s)

theorem isClosed_gapSet : IsClosed (gapSet I s) :=
  isClosed_closure.preimage OnePoint.continuous_coe

/-- `Z` with its inner disk cut down to `coreSet` and its flanks cut to the base and the receiver. -/
def trimmed (Z : Ribbon) (n : ℕ) : Ribbon :=
  { Z with inner := Z.inner ∩ coreSet (gapSet I s) n, endFlanks := Z.endFlanks ∩ (I.base ∪ I.receive s) }

theorem not_gap_of_not_oneEdge {z : ℂ} (h : pt z ∉ I.oneEdge) : z ∉ gapSet I s := by
  intro hz
  have hc : IsClosed (I.oneEdge ∪ {pole}) := by
    have e : (I.oneEdge ∪ {pole})ᶜ = pt '' {w : ℂ | w.re ≠ I.modulus} := by
      ext x
      induction x using OnePoint.rec with
      | infty =>
        constructor
        · intro hx
          exact absurd (Or.inr rfl) hx
        · rintro ⟨w, -, hw⟩
          exact absurd hw (OnePoint.coe_ne_infty w)
      | coe a =>
        constructor
        · intro hx
          exact ⟨a, fun ha => hx (Or.inl ⟨a, ha, rfl⟩), rfl⟩
        · rintro ⟨w, hw, hwa⟩ (⟨v, hv, hva⟩ | hp)
          · have e1 : w = a := OnePoint.coe_injective hwa
            have e2 : v = a := OnePoint.coe_injective hva
            subst e1 e2
            exact hw hv
          · exact OnePoint.coe_ne_infty a hp
    refine isOpen_compl_iff.1 ?_
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_ne.preimage Complex.continuous_re)
  rcases closure_minimal (sdiff_subset.trans subset_union_left) hc hz with h1 | h1
  · exact h h1
  · exact OnePoint.coe_ne_infty z h1

theorem not_gap_of_receive (hrel : ∃ O : Region, IsOpen O ∧ I.receive s = O ∩ I.oneEdge) {z : ℂ}
    (h : pt z ∈ I.receive s) : z ∉ gapSet I s := by
  intro hz
  obtain ⟨O, hO, e⟩ := hrel
  have h1 : pt z ∈ O := by
    rw [e] at h
    exact h.1
  obtain ⟨x, hxO, hx1, hx2⟩ := mem_closure_iff.1 hz O hO h1
  exact hx2 (by rw [e]; exact ⟨hxO, hx1⟩)

theorem not_oneEdge_of_lt {A : Curve} (h : A.firstTime I.oneEdge = 1) {t : ℝ} (ht : t ∈ unitInterval)
    (ht1 : t < 1) : A.run t ∉ I.oneEdge := by
  intro hA
  have hb : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | A.run t ∈ I.oneEdge}) := by
    refine ⟨0, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact zero_le_one
    · exact hx.1.1
  have : A.firstTime I.oneEdge ≤ t := csInf_le hb (mem_insert_of_mem _ ⟨ht, hA⟩)
  linarith

/-- A landing curve of `Z` stays in one of the sets `coreSet`. -/
theorem trace_core (hrel : ∃ O : Region, IsOpen O ∧ I.receive s = O ∩ I.oneEdge) (Z : Ribbon) (hZ : Z.valid)
    (hflank : Z.endFlanks ⊆ I.base ∪ I.oneEdge) (hsub : Z.outer ⊆ I.strip) (A : Curve)
    (hstart : A.start = Z.entry) (htrace : A.openTrace ⊆ Z.inner ∪ Z.endFlanks)
    (hA : trueLanding I.oneEdge (I.receive s) A) :
    ∃ n0 : ℕ, ∀ n, n0 ≤ n → A.trace ⊆ coreSet (gapSet I s) n := by
  have hcl : ∀ x : Sph, x ∈ Z.outer ∨ x ∈ Z.endFlanks → x ∉ I.oneEdge →
      ∃ z, x = pt z ∧ z ∉ gapSet I s := by
    intro x hx hxe
    have : ∃ z, x = pt z := by
      rcases hx with hx | hx
      · obtain ⟨z, -, hz⟩ := hsub hx
        exact ⟨z, hz.symm⟩
      · rcases hflank hx with ⟨z, -, hz⟩ | ⟨z, -, hz⟩ <;> exact ⟨z, hz.symm⟩
    obtain ⟨z, rfl⟩ := this
    exact ⟨z, rfl, not_gap_of_not_oneEdge I s hxe⟩
  have hcore : ∀ x ∈ closure Z.inner, x ∈ Z.outer ∨ x ∈ Z.endFlanks := by
    intro x hx
    by_cases h : x ∈ Z.endFlanks
    · exact Or.inr h
    · exact Or.inl (hZ.2.2.1 ⟨hx, h⟩)
  have hentry : Z.entry ∈ closure Z.inner := by
    obtain ⟨-, -, -, -, -, hms, -, hmo⟩ := hZ
    have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact left_mem_Icc.2 zero_le_one
    have := map_mem_closure (N17_2Window.continuous_run Z.model) h0
      (fun t ht => hmo ⟨t, ht, rfl⟩ : MapsTo Z.model.run (Ioo 0 1) Z.inner)
    exact hms ▸ this
  refine exists_coreSet (isClosed_gapSet I s)
    (isCompact_Icc.image (N17_2Window.continuous_run A)) ?_
  rintro x ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · have hf : A.run t ∈ I.receive s := by
      rw [h1]
      exact hA.1
    obtain ⟨z, -, hz⟩ := hf.1
    refine ⟨z, hz.symm, not_gap_of_receive I s hrel ?_⟩
    rw [hz]
    exact hf
  · have hne := not_oneEdge_of_lt I hA.2.2 ht h1
    refine hcl _ ?_ hne
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · have e : A.run t = Z.entry := by
        rw [← h0]
        exact hstart
      rw [e]
      exact hcore _ hentry
    · rcases htrace ⟨t, ⟨h0, h1⟩, rfl⟩ with h | h
      · exact hcore _ (subset_closure h)
      · exact Or.inr h

theorem sBall_sub_of_open {O : Set Sph} (hO : IsOpen O) {y : Sph} (hy : y ∈ O) : ∃ δ > 0, sBall y δ ⊆ O := by
  letI := CurveBorel.sphMetric
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hO y hy
  refine ⟨δ, hδ, fun z hz => h ?_⟩
  rw [Metric.mem_ball, dist_comm]
  exact lt_of_le_of_lt (CurveBorel.dist_le_sdist y z) hz

/-- The exhaustion: all but the flank clause of `ribbonFull`, and the landing events. -/
theorem exists_trim (hrel : ∃ O : Region, IsOpen O ∧ I.receive s = O ∩ I.oneEdge) (Z : Ribbon) (hZ : Z.valid)
    (hopen : IsOpen Z.inner) (hflank : Z.endFlanks ⊆ I.base ∪ I.oneEdge)
    (hm : trueLanding I.oneEdge (I.receive s) Z.model) (hsub : Z.outer ⊆ I.strip) :
    ∃ N : ℕ → Ribbon,
      (∀ n, (N n).valid ∧ IsOpen (N n).inner ∧ (N n).inner ⊆ Z.inner ∧ (N n).outer = Z.outer ∧
        (N n).chart = Z.chart ∧ (N n).entry = Z.entry ∧ (N n).exit = Z.exit ∧ (N n).model = Z.model ∧
        (N n).endFlanks ⊆ Z.endFlanks ∧ (N n).endFlanks ⊆ I.base ∪ I.receive s) ∧
      (∀ n, (∀ᶠ u in 𝓝[half] (pt 0) ⊔ 𝓝[half] pole, Z.chart u ∈ Z.inner) →
        ∀ᶠ u in 𝓝[half] (pt 0) ⊔ 𝓝[half] pole, Z.chart u ∈ (N n).inner) ∧
      (∀ n (R : Region) (ε : ℝ), 0 < ε →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall Z.entry ε \ R) (Z.model.run t) ⊆ Z.inner) →
        (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall Z.exit ε \ R) (Z.model.run t) ⊆ Z.inner) →
        ∃ δ > 0,
          (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall Z.entry δ \ R) (Z.model.run t) ⊆ (N n).inner) ∧
          (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall Z.exit δ \ R) (Z.model.run t) ⊆ (N n).inner)) ∧
      (∀ A : Curve, A.start = Z.entry → A.openTrace ⊆ Z.inner ∪ Z.endFlanks →
        trueLanding I.oneEdge (I.receive s) A → ∃ n, A.openTrace ⊆ (N n).inner ∪ (N n).endFlanks) := by
  have hv := hZ
  obtain ⟨hc, hio, hcl, hfr, hms, hmst, hmf, hmo⟩ := hv
  obtain ⟨n0, hn0⟩ := trace_core I s hrel Z hZ hflank hsub Z.model hmst (hmo.trans subset_union_left) hm
  have htr : ∀ n, Z.model.trace ⊆ coreSet (gapSet I s) (n0 + n) := fun n => hn0 _ (Nat.le_add_right _ _)
  have hen : ∀ n, Z.entry ∈ coreSet (gapSet I s) (n0 + n) := fun n =>
    htr n ⟨0, ⟨le_rfl, zero_le_one⟩, hmst⟩
  have hex : ∀ n, Z.exit ∈ coreSet (gapSet I s) (n0 + n) := fun n =>
    htr n ⟨1, ⟨zero_le_one, le_rfl⟩, hmf⟩
  refine ⟨fun n => trimmed I s Z (n0 + n), fun n => ?_, fun n hev => ?_, fun n R ε hε h0 h1 => ?_,
    fun A hstart htrace hA => ?_⟩
  · refine ⟨⟨hc, inter_subset_left.trans hio, ?_, inter_subset_left.trans hfr, hms, hmst, hmf, ?_⟩,
      hopen.inter (isOpen_coreSet _ _), inter_subset_left, rfl, rfl, rfl, rfl, rfl, inter_subset_left,
      inter_subset_right⟩
    · rintro x ⟨hx, hxf⟩
      by_cases h : x ∈ Z.endFlanks
      · exfalso
        obtain ⟨z, hz, rfl⟩ := closure_coreSet _ _ (closure_mono inter_subset_right hx)
        rcases hflank h with hb | he
        · exact hxf ⟨h, Or.inl hb⟩
        · by_cases hr : pt z ∈ I.receive s
          · exact hxf ⟨h, Or.inr hr⟩
          · exact hz.2 (self_subset_thickening (by positivity) _ (subset_closure ⟨he, hr⟩))
      · exact hcl ⟨closure_mono inter_subset_left hx, h⟩
    · rintro x ⟨t, ht, rfl⟩
      exact ⟨hmo ⟨t, ht, rfl⟩, htr n ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩⟩
  · have hchart : ContinuousOn Z.chart (closure half) := hc.1.2
    have key : ∀ p : Sph, p ∈ closure half → Z.chart p ∈ coreSet (gapSet I s) (n0 + n) →
        ∀ᶠ u in 𝓝[half] p, Z.chart u ∈ coreSet (gapSet I s) (n0 + n) := fun p hp h =>
      ((hchart p hp).mono subset_closure).eventually_mem ((isOpen_coreSet _ _).mem_nhds h)
    have a := key _ N17_2Chart.pt_zero_mem (hc.2.1.symm ▸ hen n)
    have b := key _ N17_2Chart.pole_mem (hc.2.2.symm ▸ hex n)
    exact hev.and (eventually_sup.2 ⟨a, b⟩)
  · obtain ⟨a, ha, ha'⟩ := sBall_sub_of_open (isOpen_coreSet _ _) (hen n)
    obtain ⟨b, hb, hb'⟩ := sBall_sub_of_open (isOpen_coreSet _ _) (hex n)
    have key : ∀ (p : Sph) (c δ : ℝ) (x : Sph), δ ≤ ε → δ ≤ c →
        sBall p c ⊆ coreSet (gapSet I s) (n0 + n) → connectedComponentIn (sBall p ε \ R) x ⊆ Z.inner →
        connectedComponentIn (sBall p δ \ R) x ⊆ Z.inner ∩ coreSet (gapSet I s) (n0 + n) := by
      intro p c δ x hδε hδc hsubp h
      refine subset_inter ((connectedComponentIn_mono x ?_).trans h)
        ((connectedComponentIn_subset _ _).trans (sdiff_subset.trans (fun y hy => hsubp ?_)))
      · exact sdiff_subset_sdiff_left fun y hy => lt_of_lt_of_le hy hδε
      · exact lt_of_lt_of_le hy hδc
    refine ⟨min ε (min a b), lt_min hε (lt_min ha hb), h0.mono fun t ht => ?_, h1.mono fun t ht => ?_⟩
    · exact key _ a _ _ (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) ha' ht
    · exact key _ b _ _ (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)) hb' ht
  · obtain ⟨n1, hn1⟩ := trace_core I s hrel Z hZ hflank hsub A hstart htrace hA
    refine ⟨n1, ?_⟩
    rintro x ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    rcases htrace ⟨t, ht, rfl⟩ with h | h
    · exact Or.inl ⟨h, hn1 _ (Nat.le_add_left _ _) ⟨t, htI, rfl⟩⟩
    · rcases hflank h with hb | he
      · exact Or.inr ⟨h, Or.inl hb⟩
      · exact absurd he (not_oneEdge_of_lt I hA.2.2 htI ht.2)

end IGBlueprint.Lib.N78_2Trim
