import IGBlueprint.Lib.N79_1HitPocketRoot
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.N5_2Y
/-! # Node 79.1: `LemmaO`, root over two stated lemmas (igx-s4)
`OneCut` (ig-max, "Lemma O" of `ig-79.1-contact-with-line-1`): one line of `I` alone, at a point of the old edge which
is a limit of its earlier contacts: the edge lines from a dense open set of heights below the point carry it through the
point. Proof route: a small pocket of the line before the point and `n5_2` clause 2.
`ContactGeom` (the two cuts and the two lines): line 1 closes the force mark at `tp` beyond the force mark of `I`, in the
first turn; line 2 passes through the same point as a limit of its own contacts; near that time line 1 does not touch
the edge beyond `tp`; contacts exist only if `r < 2λ` (in fact `r < q λ/2`).
`OneCut` is used for line 1 and for line 2 with one half disc; the two dense open sets meet in a rational height `x`,
and the two edge words from `x` are legal since the window holds no mark. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace IGBlueprint.Root79Line2
open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open scoped NNReal ENNReal Real Classical

/-- `A(t) = i tp` is a limit of earlier contacts of `A` with the edge, from below. -/
def Contacts (A : Curve) (t tp : ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ t' ∈ Ioo (t-δ) t, ∃ y ∈ Ioo (tp-δ) tp, A.run t' = pt ((y:ℂ)*Complex.I)

/-- **Stated lemma** (one line, one cut; `n5_2` clause 2). -/
def OneCut (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, p.r < 2*lam p.q → ∀ (s : Bool) (A : Curve), I.lineBefore p h s A →
    ∀ t ∈ Ioo (0:ℝ) 1, ∀ tp ∈ Ioo I.force (I.driver+fullTurn), A.run t = pt ((tp:ℂ)*Complex.I) → Contacts A t tp →
      ∃ η0 > (0:ℝ), ∀ c ε : ℚ, 0 < ε → (ε:ℝ) < η0 → |tp - c| < ε →
        ∃ X : Set ℝ, IsOpen X ∧ (∃ δ0 > (0:ℝ), Ioo (tp-δ0) tp ⊆ closure X) ∧ ∀ x : ℚ, (x:ℝ) ∈ X →
          (lineOf p I h s (.inr (c,ε,(x:ℝ)))).Simple ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
            (A.part a b).subarc (lineOf p I h s (.inr (c,ε,(x:ℝ))))

/-- **Stated lemma** (geometry of the two cuts and the two lines at the limit contact). -/
def ContactGeom (p : PairParameters) : Prop :=
  AtGrownL p fun I J h Φ A T => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I → (Φc ((J.force:ℂ)*Complex.I)).re = 0 →
    (∃ t ∈ Ioc (0 : ℝ) T, ∃ k : ℤ, A.run t = pt (Φc ((J.force:ℂ)*Complex.I) + k*(fullTurn*Complex.I)) ∧
      ∀ t' < t, ∃ t'' ∈ Ioo t' t, A.run t'' ∈ I.base) →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C →
      p.r < 2*lam p.q ∧ ∃ t T₀ tp : ℝ, Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I ∧
        tp ∈ Ioo I.force (I.driver+fullTurn) ∧
        t ∈ Ioo (0:ℝ) 1 ∧ A.run t = pt ((tp:ℂ)*Complex.I) ∧ Contacts A t tp ∧
        T₀ ∈ Ioo (0:ℝ) 1 ∧ B.run T₀ = pt ((tp:ℂ)*Complex.I) ∧ Contacts B T₀ tp ∧
        (∀ T' ∈ Ico (0:ℝ) 1, B.part T' 1 = C.map (fun q => pt (Φc (value q))) → T' = T₀) ∧
        ∃ q0 > tp, ∃ η > (0:ℝ), ∀ t' ∈ Ioo (t-η) (t+η), ∀ y ∈ Ioc tp q0, A.run t' ≠ pt ((y:ℂ)*Complex.I)

/-- A subarc of a simple curve is run along it by an increasing clock. -/
theorem clock_of_subarc {A E : Curve} (hA : A.Simple) (hE : E.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h : (A.part a b).subarc E) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc a b) ∧ StrictMonoOn σ (Icc a b) ∧ MapsTo σ (Icc a b) (Icc 0 1) ∧
      ∀ t ∈ Icc a b, E.run (σ t) = A.run t := by
  obtain ⟨u, hu, v, hv, heq⟩ := h
  have hrunA := N17_2Window.continuous_run A
  have hrunE := N17_2Window.continuous_run E
  have h1 : E.run u = A.run a := by
    rw [← Lib.N1_1J.part_start E u v, heq, Lib.N1_1J.part_start]
  have h2 : E.run v = A.run b := by
    rw [← Lib.N1_1J.part_finish E u v, heq, Lib.N1_1J.part_finish]
  have htr : E.run '' Icc u v = A.run '' Icc a b := by
    rw [← Lib.N15_1.trace_part E hu.1 hv.1 hv.2, heq, Lib.N15_1.trace_part A ha hab.le hb]
  have haI : a ∈ unitInterval := ⟨ha, hab.le.trans hb⟩
  have hbI : b ∈ unitInterval := ⟨ha.trans hab.le, hb⟩
  have hvI : v ∈ unitInterval := ⟨hu.1.trans hv.1, hv.2⟩
  have huv : u < v := by
    rcases hv.1.lt_or_eq with h | h
    · exact h
    · exact absurd (hA haI hbI (by rw [← h1, ← h2, h])) hab.ne
  have hsub : Icc u v ⊆ unitInterval := Icc_subset_Icc hu.1 hv.2
  have hex : ∀ t : Icc a b, ∃ s : Icc u v, E.run s = A.run t := by
    intro t
    have : A.run t ∈ E.run '' Icc u v := htr ▸ mem_image_of_mem _ t.2
    obtain ⟨s, hs, e⟩ := this
    exact ⟨⟨s, hs⟩, e⟩
  choose g hg using hex
  have hemb : IsClosedEmbedding (fun s : Icc u v => E.run s) := by
    have : CompactSpace (Icc u v) := isCompact_iff_compactSpace.1 isCompact_Icc
    exact (hrunE.comp continuous_subtype_val).isClosedEmbedding
      (fun x y h => Subtype.ext (hE (hsub x.2) (hsub y.2) h))
  have hgc : Continuous g := by
    rw [hemb.isEmbedding.continuous_iff]
    rw [show (fun s : Icc u v => E.run s) ∘ g = fun t : Icc a b => A.run t from funext hg]
    exact hrunA.comp continuous_subtype_val
  set σ : ℝ → ℝ := IccExtend hab.le (fun t => (g t : ℝ)) with hσ
  have hσc : Continuous σ := (continuous_subtype_val.comp hgc).Icc_extend'
  have hσv : ∀ t (ht : t ∈ Icc a b), σ t = g ⟨t, ht⟩ := fun t ht => IccExtend_of_mem _ _ ht
  have hrun : ∀ t ∈ Icc a b, E.run (σ t) = A.run t := by
    intro t ht
    rw [hσv t ht]
    exact hg ⟨t, ht⟩
  have hmem : ∀ t ∈ Icc a b, σ t ∈ Icc u v := by
    intro t ht
    rw [hσv t ht]
    exact (g ⟨t, ht⟩).2
  have hinj : InjOn σ (Icc a b) := by
    intro x hx y hy hxy
    apply hA ⟨ha.trans hx.1, hx.2.trans hb⟩ ⟨ha.trans hy.1, hy.2.trans hb⟩
    rw [← hrun x hx, ← hrun y hy, hxy]
  have ea : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have eb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hσa : σ a = u := hE (hsub (hmem a ea)) (hsub (left_mem_Icc.2 huv.le)) (by rw [hrun a ea, h1])
  have hσb : σ b = v := hE (hsub (hmem b eb)) (hsub (right_mem_Icc.2 huv.le)) (by rw [hrun b eb, h2])
  refine ⟨σ, hσc.continuousOn, ?_, fun t ht => hsub (hmem t ht), hrun⟩
  exact hσc.continuousOn.strictMonoOn_of_injOn_Icc hab.le (by rw [hσa, hσb]; exact huv.le) hinj

/-- An edge word from a root whose window holds no mark is legal. -/
theorem xword_legal (p : PairParameters) (hp : p.good) (hr2 : p.r < 2*lam p.q) (I : AnnularCut) (hm : I.marked)
    (c ε x : ℚ) (hε : (0:ℚ) < ε) (h1 : I.force < (c:ℝ)-2*ε) (h2 : (c:ℝ)+2*ε < I.driver+fullTurn) (s : Bool) :
    (xword p I c ε x s).legal := by
  have hk : 0 < p.q := hp.1.1
  have hd : 0 < p.d := hp.2.1
  have hdr : p.d < p.r := hp.2.2
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hfd := hm.2.2.2.2.2.2.1
  have hχ : chi p.q ≠ 0 := by
    have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hk
    have hs2 : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt hk.le
    have : 0 < 2/Real.sqrt p.q - Real.sqrt p.q/2 := by
      rw [sub_pos, div_lt_div_iff₀ two_pos hs]
      nlinarith [hp.1.2]
    exact ne_of_gt this
  have hθ : pathAngle p s * chi p.q = if s then p.d else 0 := by
    unfold pathAngle
    split
    · rw [div_mul_cancel₀ _ hχ]
    · rw [zero_mul]
  have hθ0 : 0 ≤ (if s then p.d else 0 : ℝ) := by split <;> linarith
  have hθd : (if s then p.d else 0 : ℝ) ≤ p.d := by split <;> linarith
  have hl : 0 < lam p.q := by
    change 0 < InteractingSLE.sleLambda p.q
    unfold InteractingSLE.sleLambda
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  obtain ⟨hb, hval⟩ := edgeSteps_spec p I c hε'
  set b := I.edgeSteps p c ε with hbdef
  have hv : ∀ z, z ∉ b.changes → b.value z = lam p.q - p.r := by
    intro z hz
    rw [hval z hz]
    set y := max ((c:ℝ)-2*ε) (min ((c:ℝ)+2*ε) (-z)) with hy
    have y1 : I.force < y := lt_of_lt_of_le h1 (le_max_left _ _)
    have y2 : y < I.driver+fullTurn := lt_of_le_of_lt (max_le (by linarith) (min_le_left _ _)) h2
    unfold leftHeight fullTurn
    simp only [fullTurn, mem_Icc] at hfd y2
    dsimp only
    have hπ := Real.pi_pos
    have n0 : ⌊(y - I.driver)/(2*π)⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg (by linarith [hfd.1]) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩
    rw [n0]
    simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero, ite_eq_right (not_lt.2 y1.le)]
    ring
  refine ⟨IGBlueprint.Lib.N5_2.word_ordered b p.q (-(x:ℝ)) (pathAngle p s), fun side r hr => ?_⟩
  change -2 < (b.word p.q (-(x:ℝ)) (pathAngle p s)).cum side r
  cases side
  · have h := IGBlueprint.Lib.N5_2Fin.cum_left_lim hk hb (-(x:ℝ)) (pathAngle p s) hr
    rw [hθ] at h
    have hL : IGBlueprint.Lib.N5_2Fin.limL b.value (-r + -(x:ℝ)) = lam p.q - p.r := by
      obtain ⟨z, h3, -⟩ := ((IGBlueprint.Lib.N5_2Fin.eventually_limL hb (-r + -(x:ℝ))).and self_mem_nhdsWithin).exists
      rw [← h3.2]
      exact hv z h3.1
    rw [hL] at h
    by_contra hc
    have : lam p.q * (1 + (b.word p.q (-(x:ℝ)) (pathAngle p s)).cum .left r) ≤ -lam p.q := by
      nlinarith [mul_nonneg hl.le
        (show (0:ℝ) ≤ -2 - (b.word p.q (-(x:ℝ)) (pathAngle p s)).cum .left r by linarith)]
    have hs : (if s then p.d else 0 : ℝ) < p.r := lt_of_le_of_lt hθd hdr
    linarith
  · have h := IGBlueprint.Lib.N5_2Fin.cum_right_lim hk hb (-(x:ℝ)) (pathAngle p s) hr
    rw [hθ] at h
    have hR : IGBlueprint.Lib.N5_2Fin.limR b.value (r + -(x:ℝ)) = lam p.q - p.r := by
      obtain ⟨z, h3, -⟩ := ((IGBlueprint.Lib.N5_2Fin.eventually_limR hb (r + -(x:ℝ))).and self_mem_nhdsWithin).exists
      rw [← h3.2]
      exact hv z h3.1
    rw [hR] at h
    by_contra hc
    have : lam p.q * (1 + (b.word p.q (-(x:ℝ)) (pathAngle p s)).cum .right r) ≤ -lam p.q := by
      nlinarith [mul_nonneg hl.le
        (show (0:ℝ) ≤ -2 - (b.word p.q (-(x:ℝ)) (pathAngle p s)).cum .right r by linarith)]
    linarith

theorem lemmaO_of (p : PairParameters) (hp : p.good) (h1 : OneCut p) (h2 : ContactGeom p) : LemmaO p := by
  intro I hI s hs K hK
  have e1 := ae_ae_of_given hK (h1 I hI)
  filter_upwards [h2 I hI s hs K hK, e1] with J g2 g1
  intro hm hs' hlaw hsep
  filter_upwards [g2 hm hs' hlaw hsep, g1] with h k2 k1
  intro A T hA hG Φ hR hL1 hL2 Φc hc hne hre hct B hB C hC
  obtain ⟨hr2, t, T₀, tp, hΦ, htp, ht, hAt, hcA, hT₀, hBt, hcB, huniq, q0, hq0, η, hη, haway⟩ :=
    k2 A T hA hG Φ hR hL1 hL2 Φc hc hne hre hct B hB C hC
  obtain ⟨η1, hη1, o1⟩ := k1 hr2 false A hA t ht tp htp hAt hcA
  obtain ⟨η2, hη2, o2⟩ := k1 hr2 true B hB T₀ hT₀ tp htp hBt hcB
  have hmk : I.marked := hI.1
  have hmod : 0 < I.modulus := hmk.2.2.2.1
  obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn (show (0:ℝ) < min (min η1 η2)
      (min (min ((tp - I.force)/4) ((I.driver+fullTurn - tp)/4)) (min π I.modulus/2)) from
    lt_min (lt_min hη1 hη2) (lt_min (lt_min (by linarith [htp.1]) (by linarith [htp.2]))
      (by have := lt_min Real.pi_pos hmod; linarith)))
  simp only [lt_min_iff] at hε
  obtain ⟨⟨hεa, hεb⟩, ⟨hεc, hεd⟩, hεe⟩ := hε
  have hε0' : (0:ℚ) < ε := by exact_mod_cast hε0
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show tp - (ε:ℝ) < tp + ε by linarith)
  have hcε : |tp - c| < ε := by
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨X1, hX1, ⟨δ1, hδ1, d1⟩, m1⟩ := o1 c ε hε0' hεa hcε
  obtain ⟨X2, hX2, ⟨δ2, hδ2, d2⟩, m2⟩ := o2 c ε hε0' hεb hcε
  set O := Ioo (max (max (tp-δ1) (tp-δ2)) ((c:ℝ)-ε)) tp with hO
  have hOne : O.Nonempty := nonempty_Ioo.2 (max_lt (max_lt (by linarith) (by linarith)) (by linarith))
  have hO1 : O ⊆ Ioo (tp-δ1) tp := Ioo_subset_Ioo_left ((le_max_left _ _).trans (le_max_left _ _))
  have hO2 : O ⊆ Ioo (tp-δ2) tp := Ioo_subset_Ioo_left ((le_max_right _ _).trans (le_max_left _ _))
  have hne1 : (O ∩ X1).Nonempty := by
    obtain ⟨y, hy⟩ := hOne
    exact mem_closure_iff.1 (d1 (hO1 hy)) O isOpen_Ioo hy
  have hne2 : (O ∩ X1 ∩ X2).Nonempty := by
    obtain ⟨y, hy⟩ := hne1
    exact mem_closure_iff.1 (d2 (hO2 hy.1)) _ (isOpen_Ioo.inter hX1) hy
  obtain ⟨x, ⟨hxO, hx1⟩, hx2⟩ := Rat.denseRange_cast.exists_mem_open ((isOpen_Ioo.inter hX1).inter hX2) hne2
  have hxtp : (x:ℝ) < tp := hxO.2
  have hxc : (c:ℝ)-ε < x := lt_of_le_of_lt (le_max_right _ _) hxO.1
  have hxcε : |(x:ℝ) - c| < ε := by
    rw [abs_lt]; constructor <;> linarith
  have hw : ∀ s', (xword p I c ε x s').legal := fun s' =>
    xword_legal p hp hr2 I hmk c ε x hε0' (by linarith) (by linarith) s'
  have hE : ∀ s', EdgeOk p I s' (c,ε,(x:ℝ)) := fun s' =>
    ⟨hε0', by linarith, hxcε, Or.inr ⟨x, rfl⟩, IGBlueprint.Lib.N5_2.ready_of_legal (hw s')⟩
  obtain ⟨hS1, a, b, ha, hat, htb, hb, hsub⟩ := m1 x hx1
  obtain ⟨hS2, a', b', ha', haT, hTb, hb', hsub'⟩ := m2 x hx2
  set E1 := lineOf p I h false (.inr (c,ε,(x:ℝ))) with hE1
  set E2 := lineOf p I h true (.inr (c,ε,(x:ℝ))) with hE2
  have hAs : A.Simple := hA.1
  have hBs : B.Simple := hB.1
  obtain ⟨σ, hσc, hσm, hσI, hσ⟩ := clock_of_subarc hAs hS1 ha (hat.trans htb) hb hsub
  obtain ⟨τ, hτc, hτm, hτI, hτ⟩ := clock_of_subarc hBs hS2 ha' (haT.trans hTb) hb' hsub'
  have htab : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hTab : T₀ ∈ Icc a' b' := ⟨haT.le, hTb.le⟩
  have hs1 : E1.run (σ t) = pt ((tp:ℂ)*Complex.I) := by rw [hσ t htab, hAt]
  have hs2 : E2.run (τ T₀) = pt ((tp:ℂ)*Complex.I) := by rw [hτ T₀ hTab, hBt]
  refine ⟨c, ε, x, tp, ⟨hE false, hE true, hw false, hw true⟩, hΦ, hxtp, hcε,
    ⟨σ t, hσI htab, hs1, fun t' ht' e => hS1 ht' (hσI htab) (e.trans hs1.symm)⟩, ?_,
    ⟨t, ht, hAt, hS1, a, b, ha, hat, htb, hb, hsub⟩, τ T₀, ?_, hs2,
    fun t' ht' e => hS2 ht' (hτI hTab) (e.trans hs2.symm), ?_⟩
  · set α := max a (t - η/2) with hα
    set β := min b (t + η/2) with hβ
    have hαt : α < t := max_lt hat (by linarith)
    have htβ : t < β := lt_min htb (by linarith)
    have hαab : α ∈ Icc a b := ⟨le_max_left _ _, hαt.le.trans htb.le⟩
    have hβab : β ∈ Icc a b := ⟨hat.le.trans htβ.le, min_le_left _ _⟩
    have hIab : Icc α β ⊆ Icc a b := Icc_subset_Icc hαab.1 hβab.2
    have h1' : σ α < σ t := hσm hαab htab hαt
    have h2' : σ t < σ β := hσm htab hβab htβ
    set Kc := E1.run '' (unitInterval \ Ioo (σ α) (σ β)) with hKc
    have hKcl : IsClosed Kc :=
      ((isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run E1)).isClosed
    have hpK : pt ((tp:ℂ)*Complex.I) ∉ Kc := by
      rintro ⟨u, hu, e⟩
      have := hS1 hu.1 (hσI htab) (e.trans hs1.symm)
      exact hu.2 (this ▸ ⟨h1', h2'⟩)
    have hcont : Continuous (fun y : ℝ => pt ((y:ℂ)*Complex.I)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hKcl.isOpen_compl.preimage hcont) tp hpK
    refine ⟨min q0 (tp + δ/2), lt_min hq0 (by linarith), fun y hy hmem => ?_⟩
    have hyK : pt ((y:ℂ)*Complex.I) ∉ Kc := by
      apply hball
      have h3 := hy.2.trans (min_le_right _ _)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1]
    obtain ⟨u, hu, e⟩ := hmem
    have huI : u ∈ Ioo (σ α) (σ β) := by
      by_contra hn
      exact hyK ⟨u, ⟨hu, hn⟩, e⟩
    obtain ⟨t', ht', e'⟩ := intermediate_value_Icc (hαt.trans htβ).le (hσc.mono hIab) (Ioo_subset_Icc_self huI)
    have htη : t' ∈ Ioo (t-η) (t+η) := by
      have h3 : t - η/2 ≤ α := le_max_right _ _
      have h4 : β ≤ t + η/2 := min_le_right _ _
      constructor <;> linarith [ht'.1, ht'.2]
    apply haway t' htη y ⟨hy.1, hy.2.trans (min_le_left _ _)⟩
    rw [← hσ t' (hIab ht'), e', e]
  · refine ⟨(hτI hTab).1, ?_⟩
    have hbab : b' ∈ Icc a' b' := right_mem_Icc.2 (haT.trans hTb).le
    exact (hτm hTab hbab hTb).trans_le (hτI hbab).2
  · intro T' hT' hpart δ hδ
    rw [huniq T' hT' hpart]
    have hca : ContinuousWithinAt τ (Icc a' b') T₀ := hτc T₀ hTab
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousWithinAt_iff.1 hca δ hδ
    set d := min (min δ (ρ/2)) (b' - T₀) with hd
    have hd0 : 0 < d := lt_min (lt_min hδ (by linarith)) (by linarith)
    have hdb : d ≤ b' - T₀ := min_le_right _ _
    have hTd : T₀ + d ∈ Icc a' b' := ⟨by linarith, by linarith⟩
    have hlt : τ T₀ < τ (T₀+d) := hτm hTab hTd (by linarith)
    have hsmall : τ (T₀+d) - τ T₀ < δ := by
      have h3 : d ≤ ρ/2 := (min_le_left _ _).trans (min_le_right _ _)
      have := hρ' hTd (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd0]; linarith)
      rw [Real.dist_eq, abs_lt] at this
      exact this.2
    refine ⟨d, ⟨hd0, (min_le_left _ _).trans (min_le_left _ _)⟩, τ (T₀+d) - τ T₀,
      ⟨by linarith, hsmall.le⟩, ?_⟩
    rw [add_sub_cancel]
    have hI' : Icc T₀ (T₀+d) ⊆ Icc a' b' := Icc_subset_Icc haT.le hTd.2
    have himg : τ '' Icc T₀ (T₀+d) = Icc (τ T₀) (τ (T₀+d)) := by
      apply Subset.antisymm
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨hτm.monotoneOn hTab (hI' hu) hu.1, hτm.monotoneOn (hI' hu) hTd hu.2⟩
      · exact intermediate_value_Icc (by linarith) (hτc.mono hI')
    rw [← himg, image_image]
    exact image_congr fun u hu => (hτ u (hI' hu)).symm

end IGBlueprint.Root79Line2
