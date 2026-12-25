import IGBlueprint.Lib.PrintedP4LineContact
import IGBlueprint.Lib.N28_2FinFine

/-! IG IV Theorem 1.8, last sentence, interior starts: a flow line from the tip of a line which is
followed up to its first contact makes it at the same point as the line, after the same curve.
Only endpoints of equal curve pieces and compactness are used. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib

/-- The passage of a regular ray is continuous while its trace differs from the start. -/
theorem continuousOn_rayPos {k θ : ℝ} {z : ℂ} {γ : Ray} {s u : ℝ}
    (hr : IGBlueprint.Lib.N25_1Fin.Rg (.flow k 0 0) (around hWin z) γ)
    (hI : ∀ v ∈ Icc s u, v ∈ (Passage.ray hWin z γ k θ).I)
    (hne : ∀ v ∈ Icc s u, (Ray.atClock (around hWin z) γ v).η v ≠ 0) :
    ContinuousOn (Passage.ray hWin z γ k θ).pos (Icc s u) := by
  have hw := IGBlueprint.Lib.N28_2Fin.walks_of_rg hr
  have e : ∀ v ∈ Icc s u, (Passage.ray hWin z γ k θ).pos v
      = IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) γ v + z := by
    intro v hv
    have h1 := hw.exp_logPath (t := v) (hI v hv) (hne v hv)
    have h0 : (Passage.ray hWin z γ k θ).pos v
        = Complex.exp (deck 0 (Ray.logPath (around hWin z) γ v)) + z := rfl
    have h2 : ∀ x : ℂ, deck 0 x = x := fun x => by simp [deck]
    rw [h0, h2, h1]
  refine ContinuousOn.congr (fun v hv => ?_) e
  exact ((hw.continuousAt_pos (hI v hv)).add continuousAt_const).continuousWithinAt

/-- The comparison when neither ray is back at `z` before its contact. -/
theorem sameToContact_of_ne (k θ : ℝ) (z : ℂ) (h : HField) (A : ℕ → Passage) (T Z : Set ℂ)
    (γ : Ray) (s : ℝ) (Y : Ray) (τ τ' : ℝ) (w w' : ℂ)
    (h1 : ∀ t, s < t →
      (∀ v ∈ Icc s t, v ∈ (Passage.ray hWin z γ k θ).I ∧ (Passage.ray hWin z γ k θ).pos v ∉ T) →
      FromTipRay k θ z h A T Z γ γ s t)
    (h2 : ∀ t t₁ : ℝ, FromTipRay k θ z h A T Z γ Y s t → s < t₁ →
      (∀ v ∈ Icc s t₁, v ∈ (Passage.ray hWin z γ k θ).I ∧ (Passage.ray hWin z γ k θ).pos v ∉ T) →
      SameUpTo (fun u => (Passage.ray hWin z γ k θ).piece s u)
        (fun u => (Passage.ray hWin z Y k θ).piece s u) s t₁ t)
    (hB : Contacts (Passage.ray hWin z γ k θ) T s τ w)
    (hY : Contacts (Passage.ray hWin z Y k θ) T s τ' w')
    (hall : ∀ t ∈ Ioo s τ', FromTipRay k θ z h A T Z γ Y s t)
    (hγ0 : ∀ v ∈ Ico s τ, (Ray.atClock (around hWin z) γ v).η v ≠ 0)
    (hY0 : ∀ v ∈ Ico s τ', (Ray.atClock (around hWin z) Y v).η v ≠ 0) :
    w = w' ∧ SameToContact (Passage.ray hWin z γ k θ) (Passage.ray hWin z Y k θ) s τ τ' := by
  set B := Passage.ray hWin z γ k θ with hBdef
  set C := Passage.ray hWin z Y k θ with hCdef
  obtain ⟨hsτ, hBin, hBlim, hBend⟩ := hB
  obtain ⟨hsτ', hCin, hClim, hCend⟩ := hY
  have freeB : ∀ u : ℝ, s < u → u < τ → ∀ v ∈ Icc s u, v ∈ B.I ∧ B.pos v ∉ T := by
    intro u _ hu v hv
    have := hBin v ⟨hv.1, hv.2.trans_lt hu⟩
    exact ⟨this.1, this.2.2⟩
  have contB : ∀ u : ℝ, s < u → u < τ → ContinuousOn B.pos (Icc s u) := by
    intro u hsu hu
    exact continuousOn_rayPos (h1 u hsu (freeB u hsu hu)).regular (fun v hv => (freeB u hsu hu v hv).1)
      (fun v hv => hγ0 v ⟨hv.1, hv.2.trans_lt hu⟩)
  have contC : ∀ u : ℝ, s < u → u < τ' → ContinuousOn C.pos (Icc s u) := by
    intro u hsu hu
    exact continuousOn_rayPos (hall u ⟨hsu, hu⟩).regular (fun v hv => (hCin v ⟨hv.1, hv.2.trans_lt hu⟩).1)
      (fun v hv => hY0 v ⟨hv.1, hv.2.trans_lt hu⟩)
  -- equal pieces end at the same point
  have ends : ∀ a b : ℝ, s < a → a < τ → s < b → b < τ' →
      B.piece s a = C.piece s b → B.pos a = C.pos b := by
    intro a b ha ha' hb hb' e
    have := congrArg Curve.finish e
    rw [piece_finish_of_continuousOn B ha.le (contB a ha ha'),
      piece_finish_of_continuousOn C hb.le (contC b hb hb')] at this
    exact OnePoint.coe_injective this
  -- the closed initial parts stay off the boundary of the domain which is left
  have compB : ∀ u : ℝ, s < u → u < τ → IsClosed (B.pos '' Icc s u) ∧
      ∀ x ∈ B.pos '' Icc s u, x ∈ H ∧ x ∉ T := by
    intro u hsu hu
    refine ⟨(isCompact_Icc.image_of_continuousOn (contB u hsu hu)).isClosed, ?_⟩
    rintro x ⟨v, hv, rfl⟩
    exact (hBin v ⟨hv.1, hv.2.trans_lt hu⟩).2
  have compC : ∀ u : ℝ, s < u → u < τ' → IsClosed (C.pos '' Icc s u) ∧
      ∀ x ∈ C.pos '' Icc s u, x ∈ H ∧ x ∉ T := by
    intro u hsu hu
    refine ⟨(isCompact_Icc.image_of_continuousOn (contC u hsu hu)).isClosed, ?_⟩
    rintro x ⟨v, hv, rfl⟩
    exact (hCin v ⟨hv.1, hv.2.trans_lt hu⟩).2
  have same : ∀ a b : ℝ, s < a → a < τ → s < b → b < τ' →
      (∃ c ∈ Ioc s a, B.piece s c = C.piece s b) ∨
        ∃ c ∈ Ioc s b, C.piece s c = B.piece s a := by
    intro a b ha ha' hb hb'
    exact h2 b a (hall b ⟨hb, hb'⟩) ha (freeB a ha ha')
  have nbrC : ∀ᶠ t in 𝓝[<] τ', t ∈ Ioo s τ' := Ioo_mem_nhdsLT hsτ'
  have nbrB : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo s τ := Ioo_mem_nhdsLT hsτ
  have left : ∀ u ∈ Ioo s τ, ∃ u' ∈ Ioo s τ', B.piece s u = C.piece s u' := by
    intro u hu
    by_contra hcon
    have h1 : ∀ᶠ t in 𝓝[<] τ', C.pos t ∈ B.pos '' Icc s u := by
      filter_upwards [nbrC] with t ht
      rcases same u t hu.1 hu.2 ht.1 ht.2 with ⟨c, hc, e⟩ | ⟨c, hc, e⟩
      · exact ⟨c, ⟨hc.1.le, hc.2⟩,
          ends c t hc.1 (hc.2.trans_lt hu.2) ht.1 ht.2 e⟩
      · exact (hcon ⟨c, ⟨hc.1, hc.2.trans_lt ht.2⟩, e.symm⟩).elim
    have h2 := (compB u hu.1 hu.2).2 w' ((compB u hu.1 hu.2).1.mem_of_tendsto hClim h1)
    exact hCend.elim h2.2 fun h => h h2.1
  have right : ∀ u' ∈ Ioo s τ', ∃ u ∈ Ioo s τ, B.piece s u = C.piece s u' := by
    intro u' hu'
    by_contra hcon
    have h1 : ∀ᶠ t in 𝓝[<] τ, B.pos t ∈ C.pos '' Icc s u' := by
      filter_upwards [nbrB] with t ht
      rcases same t u' ht.1 ht.2 hu'.1 hu'.2 with ⟨c, hc, e⟩ | ⟨c, hc, e⟩
      · exact (hcon ⟨c, ⟨hc.1, hc.2.trans_lt ht.2⟩, e⟩).elim
      · exact ⟨c, ⟨hc.1.le, hc.2⟩,
          (ends t c ht.1 ht.2 hc.1 (hc.2.trans_lt hu'.2) e.symm).symm⟩
    have h2 := (compC u' hu'.1 hu'.2).2 w ((compC u' hu'.1 hu'.2).1.mem_of_tendsto hBlim h1)
    exact hBend.elim h2.2 fun h => h h2.1
  refine ⟨?_, left, right⟩
  by_contra hne
  obtain ⟨U, V, hU, hV, hwU, hwV, hUV⟩ := t2_separation hne
  obtain ⟨a₀, ha₀, hsub⟩ :=
    (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hsτ).1 (hBlim (hU.mem_nhds hwU))
  -- a time of the line after which it is near its contact point
  obtain ⟨a₁, ha₁, ha₁'⟩ := exists_between ha₀.2
  have ha₁s : s < a₁ := ha₀.1.trans_lt ha₁
  have hK := compB a₁ ha₁s ha₁'
  have hw'K : w' ∉ B.pos '' Icc s a₁ := fun h =>
    hCend.elim (hK.2 w' h).2 fun h' => h' (hK.2 w' h).1
  have h1 : ∀ᶠ t in 𝓝[<] τ', False := by
    filter_upwards [nbrC, hClim (hV.mem_nhds hwV), hClim (hK.1.isOpen_compl.mem_nhds hw'K)]
      with t ht htV htK
    obtain ⟨c, hc, e⟩ := right t ht
    have ec := ends c t hc.1 hc.2 ht.1 ht.2 e
    have htV' : C.pos t ∈ V := htV
    have htK' : C.pos t ∉ B.pos '' Icc s a₁ := htK
    rcases le_or_gt c a₁ with h | h
    · exact htK' (ec ▸ ⟨c, ⟨hc.1.le, h⟩, rfl⟩)
    · have hcU : B.pos c ∈ U := hsub ⟨ha₁.trans h, hc.2⟩
      exact Set.disjoint_left.1 hUV hcU (ec ▸ htV')
  obtain ⟨_, h⟩ := h1.exists
  exact h

/-- `RayToContact` with two conditions on the line: its ray is not back at `z` before the contact,
and the contact point is not `z`. The passage of a ray is the exponential of its logarithm, so it
is the trace only where the trace differs from the start `z`; regularity of a ray does not give
this. The other ray then does not return to `z` either. -/
def RayToContactAway : Prop :=
  ∀ (k θ : ℝ) (z : ℂ) (h : HField) (A : ℕ → Passage) (T Z : Set ℂ) (γ : Ray) (s : ℝ), flowing k →
    OnlyRay k θ z h A T Z γ s →
  ∀ (Y : Ray) (τ τ' : ℝ) (w w' : ℂ),
    Contacts (Passage.ray hWin z γ k θ) T s τ w → Contacts (Passage.ray hWin z Y k θ) T s τ' w' →
    (∀ t ∈ Ioo s τ', FromTipRay k θ z h A T Z γ Y s t) →
    -- the line's ray is not back at `z`: else its passage is not continuous up to the contact
    (∀ v ∈ Ico s τ, (Ray.atClock (around hWin z) γ v).η v ≠ 0) →
    -- the contact is not at `z`: the line then stays away from `z`
    w ≠ z →
    w = w' ∧ SameToContact (Passage.ray hWin z γ k θ) (Passage.ray hWin z Y k θ) s τ τ'

/-- `rayToContactAway` with the two facts which it takes from `OnlyRay`, the second for the one
ray `Y` only. -/
theorem rayContact_of_facts (k θ : ℝ) (z : ℂ) (h : HField) (A : ℕ → Passage) (T Z : Set ℂ)
    (γ : Ray) (s : ℝ) (Y : Ray) (τ τ' : ℝ) (w w' : ℂ)
    (h1 : ∀ t, s < t →
      (∀ v ∈ Icc s t, v ∈ (Passage.ray hWin z γ k θ).I ∧ (Passage.ray hWin z γ k θ).pos v ∉ T) →
      FromTipRay k θ z h A T Z γ γ s t)
    (h2 : ∀ t t₁ : ℝ, FromTipRay k θ z h A T Z γ Y s t → s < t₁ →
      (∀ v ∈ Icc s t₁, v ∈ (Passage.ray hWin z γ k θ).I ∧ (Passage.ray hWin z γ k θ).pos v ∉ T) →
      SameUpTo (fun u => (Passage.ray hWin z γ k θ).piece s u)
        (fun u => (Passage.ray hWin z Y k θ).piece s u) s t₁ t)
    (hB : Contacts (Passage.ray hWin z γ k θ) T s τ w)
    (hY : Contacts (Passage.ray hWin z Y k θ) T s τ' w')
    (hall : ∀ t ∈ Ioo s τ', FromTipRay k θ z h A T Z γ Y s t)
    (hγ0 : ∀ v ∈ Ico s τ, (Ray.atClock (around hWin z) γ v).η v ≠ 0) (hwz : w ≠ z) :
    w = w' ∧ SameToContact (Passage.ray hWin z γ k θ) (Passage.ray hWin z Y k θ) s τ τ' := by
  refine sameToContact_of_ne k θ z h A T Z γ s Y τ τ' w w' h1 h2 hB hY hall hγ0 ?_
  intro v₁ hv₁ h0
  set B := Passage.ray hWin z γ k θ with hBdef
  set C := Passage.ray hWin z Y k θ with hCdef
  obtain ⟨hsτ, hBin, hBlim, hBend⟩ := hB
  obtain ⟨hsτ', hCin, -, -⟩ := hY
  obtain ⟨t₀, ht₀⟩ := exists_between hsτ'
  have hr := (hall t₀ ht₀).regular
  have hw := IGBlueprint.Lib.N28_2Fin.walks_of_rg hr
  -- the first time at which the other ray is back at `z`
  have hc : ContinuousOn (IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) Y) (Icc s v₁) :=
    fun v hv => (hw.continuousAt_pos
      (hCin v ⟨hv.1, hv.2.trans_lt hv₁.2⟩).1).continuousWithinAt
  have hS : IsCompact (Icc s v₁ ∩ IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) Y ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨v₀, ⟨hv₀, hz₀⟩, hmin⟩ := hS.exists_isLeast ⟨v₁, ⟨hv₁.1, le_rfl⟩, h0⟩
  have hv₀τ : v₀ < τ' := hv₀.2.trans_lt hv₁.2
  have hsv₀ : s < v₀ := by
    refine hv₀.1.lt_of_ne fun e => ?_
    have h1 : (Ray.atClock (around hWin z) Y s).η s = 0 := by
      have h2 : (Ray.atClock (around hWin z) Y v₀).η v₀ = 0 := hz₀
      rwa [← e] at h2
    rw [(hall t₀ ht₀).past s le_rfl] at h1
    exact hγ0 s ⟨le_rfl, hsτ⟩ h1
  have neY : ∀ v ∈ Ico s v₀, (Ray.atClock (around hWin z) Y v).η v ≠ 0 := fun v hv h1 =>
    not_lt_of_ge (hmin ⟨⟨hv.1, hv.2.le.trans hv₀.2⟩, h1⟩) hv.2
  have contC : ∀ t : ℝ, s < t → t < v₀ → ContinuousOn C.pos (Icc s t) := by
    intro t hst ht
    exact continuousOn_rayPos (hall t ⟨hst, ht.trans hv₀τ⟩).regular
      (fun v hv => (hCin v ⟨hv.1, (hv.2.trans_lt ht).trans hv₀τ⟩).1)
      (fun v hv => neY v ⟨hv.1, hv.2.trans_lt ht⟩)
  have freeB : ∀ u : ℝ, s < u → u < τ → ∀ v ∈ Icc s u, v ∈ B.I ∧ B.pos v ∉ T := by
    intro u _ hu v hv
    have := hBin v ⟨hv.1, hv.2.trans_lt hu⟩
    exact ⟨this.1, this.2.2⟩
  have contB : ∀ u : ℝ, s < u → u < τ → ContinuousOn B.pos (Icc s u) := by
    intro u hsu hu
    exact continuousOn_rayPos (h1 u hsu (freeB u hsu hu)).regular
      (fun v hv => (freeB u hsu hu v hv).1) (fun v hv => hγ0 v ⟨hv.1, hv.2.trans_lt hu⟩)
  have hCz : Tendsto C.pos (𝓝[<] v₀) (𝓝 z) := by
    have h1 : Tendsto (IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) Y) (𝓝[<] v₀) (𝓝 0) := by
      have h2 := (hw.continuousAt_pos (hCin v₀ ⟨hv₀.1, hv₀τ⟩).1).tendsto
      rw [show IGBlueprint.Lib.N25_6Fin.posAt (around hWin z) Y v₀ = 0 from hz₀] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h3 := h1.add_const z
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hsv₀] with v hv
    have h4 := hw.exp_logPath (t := v) (hCin v ⟨hv.1.le, hv.2.trans hv₀τ⟩).1 (neY v ⟨hv.1.le, hv.2⟩)
    have h5 : C.pos v = Complex.exp (deck 0 (Ray.logPath (around hWin z) Y v)) + z := rfl
    have h6 : ∀ x : ℂ, deck 0 x = x := fun x => by simp [deck]
    rw [h5, h6, h4]
  -- the line stays away from `z`
  have offz : ∀ u : ℝ, B.pos u ≠ z := by
    intro u h1
    have h5 : B.pos u = Complex.exp (deck 0 (Ray.logPath (around hWin z) γ u)) + z := rfl
    rw [h5] at h1
    exact Complex.exp_ne_zero _ (add_eq_right.1 h1)
  obtain ⟨U, V, hU, hV, hwU, hzV, hUV⟩ := t2_separation hwz
  obtain ⟨a₀, ha₀, hsub⟩ :=
    (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hsτ).1 (hBlim (hU.mem_nhds hwU))
  obtain ⟨a₁, ha₁, ha₁'⟩ := exists_between ha₀.2
  have ha₁s : s < a₁ := ha₀.1.trans_lt ha₁
  have hK : IsClosed (B.pos '' Icc s a₁) :=
    (isCompact_Icc.image_of_continuousOn (contB a₁ ha₁s ha₁')).isClosed
  have hzK : z ∉ B.pos '' Icc s a₁ := fun ⟨u, _, e⟩ => offz u e
  -- a time at which the other ray is near `z`
  obtain ⟨t, ht, htV, htK⟩ : ∃ t ∈ Ioo s v₀, C.pos t ∈ V ∧ C.pos t ∉ B.pos '' Icc s a₁ := by
    have h1 : ∀ᶠ t in 𝓝[<] v₀, t ∈ Ioo s v₀ ∧ C.pos t ∈ V ∧ C.pos t ∉ B.pos '' Icc s a₁ := by
      filter_upwards [Ioo_mem_nhdsLT hsv₀, hCz (hV.mem_nhds hzV),
        hCz (hK.isOpen_compl.mem_nhds hzK)] with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact h1.exists
  have htτ' : t < τ' := ht.2.trans hv₀τ
  have hL : IsClosed (C.pos '' Icc s t) :=
    (isCompact_Icc.image_of_continuousOn (contC t ht.1 ht.2)).isClosed
  have hin : ∀ᶠ t₁ in 𝓝[<] τ, B.pos t₁ ∈ C.pos '' Icc s t := by
    filter_upwards [Ioo_mem_nhdsLT hsτ] with t₁ ht₁
    rcases h2 t t₁ (hall t ⟨ht.1, htτ'⟩) ht₁.1 (freeB t₁ ht₁.1 ht₁.2) with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
    · have huτ : u < τ := hu.2.trans_lt ht₁.2
      have e' := congrArg Curve.finish e
      rw [piece_finish_of_continuousOn B hu.1.le (contB u hu.1 huτ),
        piece_finish_of_continuousOn C ht.1.le (contC t ht.1 ht.2)] at e'
      have e'' : B.pos u = C.pos t := OnePoint.coe_injective e'
      exfalso
      rcases le_or_gt u a₁ with h3 | h3
      · exact htK ⟨u, ⟨hu.1.le, h3⟩, e''⟩
      · have hcU : B.pos u ∈ U := hsub ⟨ha₁.trans h3, huτ⟩
        exact Set.disjoint_left.1 hUV hcU (e'' ▸ htV)
    · have huv : u < v₀ := hu.2.trans_lt ht.2
      have e' := congrArg Curve.finish e
      rw [piece_finish_of_continuousOn C hu.1.le (contC u hu.1 huv),
        piece_finish_of_continuousOn B ht₁.1.le (contB t₁ ht₁.1 ht₁.2)] at e'
      exact ⟨u, ⟨hu.1.le, hu.2⟩, OnePoint.coe_injective e'⟩
  obtain ⟨u, hu, e⟩ := hL.mem_of_tendsto hBlim hin
  have hoff := (hCin u ⟨hu.1, hu.2.trans_lt htτ'⟩).2
  rw [e] at hoff
  exact hBend.elim hoff.2 fun h => h hoff.1

theorem rayToContactAway : RayToContactAway := by
  intro k θ z h A T Z γ s _ ho Y τ τ' w w' hB hY hall hγ0 hwz
  exact rayContact_of_facts k θ z h A T Z γ s Y τ τ' w w' ho.1 (ho.2 Y) hB hY hall hγ0 hwz

end IGBlueprint.PrintedIV
