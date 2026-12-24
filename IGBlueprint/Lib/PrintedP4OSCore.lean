import IGBlueprint.Lib.PrintedP4OSLoop

/-!
# Boundary values of a disc chart on finitely many arcs which do not cross

A chart of the disc with continuous boundary values, onto a region off finitely many arcs which pairwise do not cross,
and with its boundary values on those arcs.  Off finitely many angles, the boundary values run strictly monotonically
along one arc.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedCore

open Set Filter Topology Metric Complex IGBlueprint.Lib.SectorSeparation IGBlueprint.Lib.ArcNonconstancy
  IGBlueprint.PrintedIV.OneSidedLoop
open scoped Real

/-- `S` does not cross `A`: it is the limit of connected sets off `A`. -/
def NonCross (A S : Set ℂ) : Prop :=
  ∀ ε > 0, ∃ C : Set ℂ, IsPreconnected C ∧ Disjoint C A ∧ C ⊆ thickening ε S ∧ S ⊆ thickening ε C

variable {F : SphereMap} {U : Region}

/-- Two interlaced pairs of boundary values cannot be on two arcs which do not cross. -/
theorem no_alternation (hF : Extended F disc U) {α : ℝ → ℂ} (hαc : ContinuousOn α (Icc 0 1))
    (hαi : InjOn α (Icc 0 1)) (hαU : ∀ s ∈ Icc (0 : ℝ) 1, pt (α s) ∉ U) {S : Set ℂ} (hS : IsCompact S)
    (hSU : ∀ w ∈ S, pt w ∉ U) (hnc : NonCross (α '' Icc 0 1) S) {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hda : d < a + 2 * π) {sa sc : ℝ} (hsa : sa ∈ Icc (0 : ℝ) 1) (hsc : sc ∈ Icc (0 : ℝ) 1)
    (ha : F (cpt a) = pt (α sa)) (hc : F (cpt c) = pt (α sc)) (haS : α sa ∉ S) (hcS : α sc ∉ S) {vb vd : ℂ}
    (hb : F (cpt b) = pt vb) (hd : F (cpt d) = pt vd) (hbS : vb ∈ S) (hdS : vd ∈ S) (hbα : vb ∉ α '' Icc 0 1)
    (hdα : vd ∉ α '' Icc 0 1) : False := by
  -- the two closed radii
  set R : ℝ → Set Sph := fun t => (fun r => F (pt (polar r t))) '' Icc 0 1 with hR
  have hRc : ∀ t, IsCompact (R t) := fun t => by
    refine isCompact_Icc.image_of_continuousOn (hF.2.comp ?_ fun r hr => ?_)
    · exact (OnePoint.continuous_coe.comp
        (continuous_ofReal.mul continuous_const)).continuousOn
    · have : polar r t ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_polar hr.1]
        exact hr.2
      exact image_closedBall_subset (mem_image_of_mem pt this)
  set T : Set ℂ := {w | pt w ∈ R a ∪ R c} with hT
  have hTc : IsClosed T := ((hRc a).union (hRc c)).isClosed.preimage OnePoint.continuous_coe
  have hRU : ∀ t, ∀ y ∈ R t, y ∈ U ∨ y = F (cpt t) := by
    rintro t _ ⟨r, hr, rfl⟩
    rcases eq_or_lt_of_le hr.2 with h | h
    · right
      dsimp only
      rw [h, pt_polar_one]
    · exact Or.inl (mem_U hF (polar_mem_ball hr.1 h t))
  have hST : Disjoint S T := disjoint_left.2 fun w hw h => by
    rcases h with h | h
    · rcases hRU a _ h with h | h
      · exact hSU w hw h
      · exact haS (OnePoint.coe_injective (h.trans ha) ▸ hw)
    · rcases hRU c _ h with h | h
      · exact hSU w hw h
      · exact hcS (OnePoint.coe_injective (h.trans hc) ▸ hw)
  obtain ⟨δ, hδ, hδd⟩ := hST.exists_thickenings hS hTc
  have hTα : IsClosed (T ∪ α '' Icc 0 1) := hTc.union (isCompact_Icc.image_of_continuousOn hαc).isClosed
  have free : ∀ v ∈ S, v ∉ α '' Icc 0 1 → ∃ ρ > 0, Disjoint (ball v ρ) (T ∪ α '' Icc 0 1) := fun v hv hvα => by
    have : v ∈ (T ∪ α '' Icc 0 1)ᶜ := by
      rintro (h | h)
      · exact disjoint_left.1 hST hv h
      · exact hvα h
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 hTα.isOpen_compl v this
    exact ⟨ρ, hρ, disjoint_left.2 fun w hw => h hw⟩
  obtain ⟨ρb, hρb, hfb⟩ := free vb hbS hbα
  obtain ⟨ρd, hρd, hfd⟩ := free vd hdS hdα
  set ε := min δ (min ρb ρd) with hε
  have hε0 : 0 < ε := lt_min hδ (lt_min hρb hρd)
  obtain ⟨C, hC, hCα, hCS, hSC⟩ := hnc ε hε0
  have hCT : Disjoint C (T ∪ α '' Icc 0 1) := by
    refine disjoint_union_right.2 ⟨disjoint_left.2 fun w hw hwT => ?_, hCα⟩
    have h1 : w ∈ thickening δ S := thickening_mono (min_le_left _ _) _ (hCS hw)
    exact disjoint_left.1 hδd h1 (self_subset_thickening hδ _ hwT)
  -- join the two points of `S` to `C`
  have join : ∀ v ∈ S, ∀ ρ, ε ≤ ρ → Disjoint (ball v ρ) (T ∪ α '' Icc 0 1) →
      ∃ y ∈ C, segment ℝ y v ⊆ (T ∪ α '' Icc 0 1)ᶜ := by
    intro v hv ρ hερ hfr
    obtain ⟨y, hy, hyv⟩ := mem_thickening_iff.1 (hSC hv)
    refine ⟨y, hy, fun w hw => disjoint_left.1 hfr ?_⟩
    have : segment ℝ y v ⊆ ball v ρ :=
      (convex_ball v ρ).segment_subset (by rw [mem_ball, dist_comm]; exact hyv.trans_le hερ)
        (mem_ball_self (hε0.trans_le hερ))
    exact this hw
  obtain ⟨yb, hyb, hsb⟩ := join vb hbS ρb ((min_le_right _ _).trans (min_le_left _ _)) hfb
  obtain ⟨yd, hyd, hsd⟩ := join vd hdS ρd ((min_le_right _ _).trans (min_le_right _ _)) hfd
  set C' := (C ∪ segment ℝ yb vb) ∪ segment ℝ yd vd with hC'
  have hC'c : IsPreconnected C' := by
    have h1 : IsPreconnected (C ∪ segment ℝ yb vb) :=
      hC.union yb hyb (left_mem_segment ℝ yb vb) (convex_segment yb vb).isPreconnected
    exact h1.union yd (Or.inl hyd) (left_mem_segment ℝ yd vd) (convex_segment yd vd).isPreconnected
  have hC'off : ∀ w ∈ C', w ∉ T ∪ α '' Icc 0 1 := by
    rintro w ((h | h) | h)
    · exact disjoint_left.1 hCT h
    · exact hsb h
    · exact hsd h
  set E : Set Sph := pt '' C' with hE
  have hEc : IsPreconnected E := hC'c.image pt OnePoint.continuous_coe.continuousOn
  have hEb : F (cpt b) ∈ E := hb ▸ mem_image_of_mem pt (Or.inl (Or.inr (right_mem_segment ℝ yb vb)))
  have hEd : F (cpt d) ∈ E := hd ▸ mem_image_of_mem pt (Or.inr (right_mem_segment ℝ yd vd))
  have hEr : ∀ t, t = a ∨ t = c → ∀ r, 0 ≤ r → r ≤ 1 → F (pt (polar r t)) ∉ E := by
    rintro t ht r hr0 hr1 ⟨w, hw, h⟩
    refine hC'off w hw (Or.inl ?_)
    have : pt w ∈ R t := h ▸ ⟨r, ⟨hr0, hr1⟩, rfl⟩
    rcases ht with rfl | rfl
    · exact Or.inl this
    · exact Or.inr this
  by_cases hac : F (cpt a) = F (cpt c)
  · refine loop_separated hF hab hbc hcd hda hac (fun h => hbα ?_) (fun h => hdα ?_) hEc ?_ hEb hEd
    · rw [hb, ha] at h
      exact OnePoint.coe_injective h ▸ mem_image_of_mem α hsa
    · rw [hd, ha] at h
      exact OnePoint.coe_injective h ▸ mem_image_of_mem α hsa
    · intro r hr0 hr1
      exact ⟨hEr a (Or.inl rfl) r hr0 hr1, hEr c (Or.inr rfl) r hr0 hr1⟩
  · have hne : sa ≠ sc := fun h => hac (by rw [ha, hc, h])
    set g : ℝ → ℝ := fun s => sa + s * (sc - sa) with hg
    have hgm : MapsTo g (Icc 0 1) (Icc 0 1) := fun s hs => by
      have h1 : g s = (1 - s) * sa + s * sc := by rw [hg]; ring
      rw [h1]
      have := (convex_Icc (0 : ℝ) 1) hsa hsc (show 0 ≤ 1 - s by linarith [hs.2]) hs.1 (by ring)
      simpa using this
    set β : ℝ → Sph := fun s => pt (α (g s)) with hβ
    have hβc : ContinuousOn β (Icc 0 1) :=
      OnePoint.continuous_coe.comp_continuousOn (hαc.comp (by fun_prop) hgm)
    have hβi : InjOn β (Icc 0 1) := fun s hs s' hs' h => by
      have h1 := hαi (hgm hs) (hgm hs') (OnePoint.coe_injective h)
      rw [hg] at h1
      exact mul_right_cancel₀ (sub_ne_zero.2 hne.symm) (add_left_cancel h1)
    have h0 : β 0 = F (cpt a) := by simp [hβ, hg, ha]
    have h1 : β 1 = F (cpt c) := by simp [hβ, hg, hc]
    refine arc_separated_disc hF hab hbc hcd hda hβc hβi (fun s hs => hαU _ (hgm hs)) h0 h1 hEc
      (fun r hr0 hr1 => hEr a (Or.inl rfl) r hr0 hr1.le) (fun r hr0 hr1 => hEr c (Or.inr rfl) r hr0 hr1.le) ?_ hEb hEd
    refine disjoint_left.2 ?_
    rintro y ⟨w, hw, rfl⟩ ⟨s, hs, h⟩
    exact hC'off w hw (Or.inr ⟨g s, hgm hs, OnePoint.coe_injective h⟩)

/-- Along one arc the boundary value turns back only about its extreme values. -/
theorem turn_back (hF : Extended F disc U) {β : ℝ → ℂ} (hβ : ∀ t, F (cpt t) = pt (β t)) {α : ℝ → ℂ}
    (hαc : ContinuousOn α (Icc 0 1)) (hαi : InjOn α (Icc 0 1)) (hαU : ∀ s ∈ Icc (0 : ℝ) 1, pt (α s) ∉ U)
    {h : ℝ → ℝ} {p q : ℝ} (hpq : q - p < 2 * π) (hh : ∀ t ∈ Icc p q, h t ∈ Icc (0 : ℝ) 1 ∧ α (h t) = β t)
    {s s' b d : ℝ} (hs : p ≤ s) (hs' : s' ≤ q) (hsb : s < b) (hbs : b < s') (hd : d ∈ Icc p q)
    (hdout : d < s ∨ s' < d) (he : h s = h s') : ¬ (h s < h b ∧ h s < h d) ∧ ¬ (h b < h s ∧ h d < h s) := by
  have hsI : s ∈ Icc p q := ⟨hs, by linarith⟩
  have hs'I : s' ∈ Icc p q := ⟨by linarith, hs'⟩
  have hbI : b ∈ Icc p q := ⟨by linarith, by linarith⟩
  have hper : ∀ t, F (cpt (t + 2 * π)) = F (cpt t) := fun t => by
    have : cpt (t + 2 * π) = cpt t := by
      show pt (cis (t + 2 * π)) = pt (cis t)
      rw [cis, cis]
      push_cast
      rw [add_mul]
      exact congrArg pt (Complex.exp_periodic _)
    rw [this]
  obtain ⟨d', hsd, hds, hdv⟩ : ∃ d', s' < d' ∧ d' < s + 2 * π ∧ F (cpt d') = F (cpt d) := by
    rcases hdout with h' | h'
    · exact ⟨d + 2 * π, by linarith [hd.1], by linarith, hper d⟩
    · exact ⟨d, h', by linarith [hd.2], rfl⟩
  have val : ∀ t ∈ Icc p q, F (cpt t) = pt (α (h t)) := fun t ht => by rw [hβ, (hh t ht).2]
  have key : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Icc 0 1 → h s ∉ I → h b ∈ I → h d ∈ I → False := by
    intro I hI hI01 hsI' hbI' hdI'
    set E : Set Sph := pt '' (α '' I) with hE
    have hEc : IsPreconnected E :=
      (hI.image α (hαc.mono hI01)).image pt OnePoint.continuous_coe.continuousOn
    have hEs : F (cpt s) ∉ E := by
      rw [val s hsI]
      rintro ⟨_, ⟨u, hu, rfl⟩, h'⟩
      exact hsI' (hαi (hI01 hu) (hh s hsI).1 (OnePoint.coe_injective h') ▸ hu)
    refine loop_separated hF (a := s) (b := b) (c := s') (d := d') hsb hbs hsd hds
      (by rw [val s hsI, val s' hs'I, he]) (fun h' => ?_) (fun h' => ?_) hEc (fun r hr0 hr1 => ?_)
      (show F (cpt b) ∈ E by rw [val b hbI]; exact ⟨_, mem_image_of_mem α hbI', rfl⟩)
      (show F (cpt d') ∈ E by rw [hdv, val d hd]; exact ⟨_, mem_image_of_mem α hdI', rfl⟩)
    · rw [val b hbI, val s hsI] at h'
      exact hsI' (hαi (hh b hbI).1 (hh s hsI).1 (OnePoint.coe_injective h') ▸ hbI')
    · rw [hdv, val d hd, val s hsI] at h'
      exact hsI' (hαi (hh d hd).1 (hh s hsI).1 (OnePoint.coe_injective h') ▸ hdI')
    · have off : ∀ t, F (cpt t) ∉ E → F (pt (polar r t)) ∉ E := fun t ht => by
        rcases eq_or_lt_of_le hr1 with h1 | h1
        · rwa [h1, pt_polar_one]
        rintro ⟨_, ⟨u, hu, rfl⟩, h'⟩
        exact hαU u (hI01 hu) (h' ▸ mem_U hF (polar_mem_ball hr0 h1 t))
      exact ⟨off s hEs, off s' (by rwa [val s' hs'I, ← he, ← val s hsI])⟩
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · exact key (Ioc (h s) 1) isPreconnected_Ioc
      (fun u hu => ⟨(hh s hsI).1.1.trans hu.1.le, hu.2⟩) (fun h' => lt_irrefl _ h'.1)
      ⟨h1, (hh b hbI).1.2⟩ ⟨h2, (hh d hd).1.2⟩
  · exact key (Ico 0 (h s)) isPreconnected_Ico
      (fun u hu => ⟨hu.1, hu.2.le.trans (hh s hsI).1.2⟩) (fun h' => lt_irrefl _ h'.2)
      ⟨(hh b hbI).1.1, h1⟩ ⟨(hh d hd).1.1, h2⟩

/-- Off two points, the parameter along one arc is injective on every subinterval. -/
theorem injective_off (hF : Extended F disc U) {β : ℝ → ℂ} (hβ : ∀ t, F (cpt t) = pt (β t)) {α : ℝ → ℂ}
    (hαc : ContinuousOn α (Icc 0 1)) (hαi : InjOn α (Icc 0 1)) (hαU : ∀ s ∈ Icc (0 : ℝ) 1, pt (α s) ∉ U)
    {h : ℝ → ℝ} {p q : ℝ} (hpq : q - p < 2 * π) (hhc : ContinuousOn h (Icc p q))
    (hh : ∀ t ∈ Icc p q, h t ∈ Icc (0 : ℝ) 1 ∧ α (h t) = β t) :
    ∃ Z : Set ℝ, Z.Finite ∧ ∀ u v, p ≤ u → v ≤ q → (∀ z ∈ Z, z ∉ Icc u v) → InjOn h (Icc u v) := by
  rcases (Icc p q).eq_empty_or_nonempty with he | hne
  · refine ⟨∅, finite_empty, fun u v hu hv _ x hx => ?_⟩
    exact absurd (he ▸ (⟨hu.trans hx.1, hx.2.trans hv⟩ : x ∈ Icc p q)) (notMem_empty x)
  obtain ⟨m0, hm0, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hhc
  obtain ⟨m1, hm1, hmin⟩ := isCompact_Icc.exists_isMinOn hne hhc
  refine ⟨{m0, m1}, (finite_singleton _).insert _, fun u v hu hv hz => ?_⟩
  have main : ∀ s ∈ Icc u v, ∀ s' ∈ Icc u v, s < s' → h s ≠ h s' := by
    intro s hs s' hs' hlt he
    obtain ⟨b, hb, hbne⟩ : ∃ b ∈ Ioo s s', h b ≠ h s := by
      by_contra hcon
      push Not at hcon
      refine not_const_on_arc hF hlt (pt (α (h s))) fun t ht => ?_
      have ht' : t ∈ Icc p q := ⟨by linarith [hs.1, ht.1], by linarith [hs'.2, ht.2]⟩
      rw [hβ, ← (hh t ht').2, hcon t ht]
    have out : ∀ m ∈ ({m0, m1} : Set ℝ), m < s ∨ s' < m := fun m hm => by
      by_contra hcon
      push Not at hcon
      exact hz m hm ⟨hs.1.trans hcon.1, hcon.2.trans hs'.2⟩
    have tb := fun d hd hdo => turn_back hF hβ hαc hαi hαU hpq hh (s := s) (s' := s') (b := b) (d := d)
      (hu.trans hs.1) (hs'.2.trans hv) hb.1 hb.2 hd hdo he
    have hbI : b ∈ Icc p q := ⟨by linarith [hs.1, hb.1], by linarith [hs'.2, hb.2]⟩
    rcases lt_or_gt_of_ne hbne with hlt' | hlt'
    · exact (tb m1 hm1 (out m1 (Or.inr rfl))).2 ⟨hlt', (hmin hbI).trans_lt hlt'⟩
    · exact (tb m0 hm0 (out m0 (Or.inl rfl))).1 ⟨hlt', hlt'.trans_le (hmax hbI)⟩
  intro s hs s' hs' he
  rcases lt_trichotomy s s' with hlt | heq | hlt
  · exact absurd he (main s hs s' hs' hlt)
  · exact heq
  · exact absurd he.symm (main s' hs' s hs hlt)

/-- Two sets of reals which do not alternate four times are separated outside four points. -/
theorem separate_two {X Y : Set ℝ} (hX : BddBelow X ∧ BddAbove X) (hY : BddBelow Y ∧ BddAbove Y)
    (h1 : ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ X, ∀ d ∈ Y, a < b → b < c → c < d → False)
    (h2 : ∀ a ∈ Y, ∀ b ∈ X, ∀ c ∈ Y, ∀ d ∈ X, a < b → b < c → c < d → False) {u v : ℝ}
    (hz : ∀ z ∈ ({sInf X, sSup X, sInf Y, sSup Y} : Set ℝ), z ∉ Ioo u v) {x y : ℝ} (hx : x ∈ X) (hy : y ∈ Y)
    (hxI : x ∈ Ioo u v) (hyI : y ∈ Ioo u v) (hxy : x ≠ y) : False := by
  have low : ∀ {W : Set ℝ}, BddBelow W → sInf W ∉ Ioo u v → ∀ w ∈ W, w ∈ Ioo u v → ∀ m, u < m → ∃ w' ∈ W, w' < m := by
    intro W hW hn w hw hwI m hm
    have h3 : sInf W ≤ u := by
      by_contra hc
      exact hn ⟨not_le.1 hc, (csInf_le hW hw).trans_lt hwI.2⟩
    exact exists_lt_of_csInf_lt ⟨w, hw⟩ (h3.trans_lt hm)
  have high : ∀ {W : Set ℝ}, BddAbove W → sSup W ∉ Ioo u v → ∀ w ∈ W, w ∈ Ioo u v → ∀ m, m < v → ∃ w' ∈ W, m < w' := by
    intro W hW hn w hw hwI m hm
    have h3 : v ≤ sSup W := by
      by_contra hc
      exact hn ⟨hwI.1.trans_le (le_csSup hW hw), not_le.1 hc⟩
    exact exists_lt_of_lt_csSup ⟨w, hw⟩ (hm.trans_le h3)
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · obtain ⟨y', hy', hy'x⟩ := low hY.1 (hz _ (by simp)) y hy hyI x hxI.1
    obtain ⟨x', hx', hyx'⟩ := high hX.2 (hz _ (by simp)) x hx hxI y hyI.2
    exact h2 y' hy' x hx y hy x' hx' hy'x hlt hyx'
  · obtain ⟨x', hx', hx'y⟩ := low hX.1 (hz _ (by simp)) x hx hxI y hyI.1
    obtain ⟨y', hy', hxy'⟩ := high hY.2 (hz _ (by simp)) y hy hyI x hxI.2
    exact h1 x' hx' y hy x hx y' hy' hx'y hlt hxy'

/-- Finitely many sets which cover an interval and pairwise do not alternate: off finitely many points, every
subinterval lies in one of them. -/
theorem one_of {n : ℕ} (K : Fin n → Set ℝ) (hK : ∀ i, K i ⊆ Ico 0 (2 * π))
    (hcov : ∀ t ∈ Ico 0 (2 * π), ∃ i, t ∈ K i)
    (halt : ∀ i j, i ≠ j → (∀ a ∈ K i \ K j, ∀ b ∈ K j \ K i, ∀ c ∈ K i \ K j, ∀ d ∈ K j \ K i,
      a < b → b < c → c < d → False)) :
    ∃ Z : Set ℝ, Z.Finite ∧ ∀ u v, 0 ≤ u → u < v → v ≤ 2 * π → (∀ z ∈ Z, z ∉ Ioo u v) →
      ∃ i, Ioo u v ⊆ K i := by
  set Z : Set ℝ := ⋃ i, ⋃ j, {sInf (K i \ K j), sSup (K i \ K j), sInf (K j \ K i), sSup (K j \ K i)} with hZ
  refine ⟨Z, finite_iUnion fun i => finite_iUnion fun j => by simp, fun u v hu huv hv hz => ?_⟩
  have hbdd : ∀ i j, BddBelow (K i \ K j) ∧ BddAbove (K i \ K j) := fun i j =>
    ⟨⟨0, fun t ht => (hK i ht.1).1⟩, ⟨2 * π, fun t ht => (hK i ht.1).2.le⟩⟩
  have cmp : ∀ i j, K i ∩ Ioo u v ⊆ K j ∨ K j ∩ Ioo u v ⊆ K i := by
    intro i j
    by_cases hij : i = j
    · exact Or.inl (hij ▸ inter_subset_left)
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨x, hx, hxj⟩, ⟨y, hy, hyi⟩⟩ := not_subset.1 hcon.1, not_subset.1 hcon.2
    refine separate_two (hbdd i j) (hbdd j i) (halt i j hij) (halt j i (Ne.symm hij))
      (fun z hz' => hz z (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, hz'⟩⟩)) ⟨hx.1, hxj⟩ ⟨hy.1, hyi⟩ hx.2 hy.2 ?_
    rintro rfl
    exact hyi hx.1
  have best : ∀ s : Finset (Fin n), s.Nonempty → ∃ m ∈ s, ∀ i ∈ s, K i ∩ Ioo u v ⊆ K m := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun i hi => by
        rw [Finset.mem_singleton.1 hi]
        exact inter_subset_left⟩
    | cons a s has _ ih =>
      obtain ⟨m, hm, hbig⟩ := ih
      rcases cmp a m with h | h
      · refine ⟨m, Finset.mem_cons_of_mem hm, fun i hi => ?_⟩
        rcases Finset.mem_cons.1 hi with rfl | hi
        · exact h
        · exact hbig i hi
      · refine ⟨a, Finset.mem_cons_self _ _, fun i hi => ?_⟩
        rcases Finset.mem_cons.1 hi with rfl | hi
        · exact inter_subset_left
        · exact fun t ht => h ⟨hbig i hi ht, ht.2⟩
  have mid : (u + v) / 2 ∈ Ico 0 (2 * π) := ⟨by linarith, by linarith⟩
  obtain ⟨i0, -⟩ := hcov _ mid
  obtain ⟨m, -, hm⟩ := best Finset.univ ⟨i0, Finset.mem_univ _⟩
  refine ⟨m, fun t ht => ?_⟩
  obtain ⟨i, hi⟩ := hcov t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact hm i (Finset.mem_univ _) ⟨hi, ht⟩

/-- **Boundary values on arcs which do not cross.** Off finitely many angles the boundary values of the chart run
strictly monotonically along one of the arcs. -/
theorem one_arc (hF : Extended F disc U) {β : ℝ → ℂ} (hβ : ∀ t, F (cpt t) = pt (β t)) (hβc : Continuous β)
    {n : ℕ} (α : Fin n → ℝ → ℂ) (hαc : ∀ i, ContinuousOn (α i) (Icc 0 1)) (hαi : ∀ i, InjOn (α i) (Icc 0 1))
    (hαU : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, pt (α i s) ∉ U) (hcov : ∀ t, ∃ i, β t ∈ α i '' Icc 0 1)
    (hnc : ∀ i j, i ≠ j → NonCross (α i '' Icc 0 1) (α j '' Icc 0 1) ∨ NonCross (α j '' Icc 0 1) (α i '' Icc 0 1) ∨
      α i '' Icc 0 1 ⊆ α j '' Icc 0 1 ∨ α j '' Icc 0 1 ⊆ α i '' Icc 0 1) :
    ∃ Q : Set ℝ, Q.Finite ∧ ∀ t ∈ Ico 0 (2 * π), t ∉ Q → ∃ δ > 0, ∃ i, ∃ h : ℝ → ℝ,
      ContinuousOn h (Ioo (t - δ) (t + δ)) ∧ (StrictMonoOn h (Ioo (t - δ) (t + δ)) ∨
        StrictAntiOn h (Ioo (t - δ) (t + δ))) ∧ ∀ t' ∈ Ioo (t - δ) (t + δ), h t' ∈ Ioo (0 : ℝ) 1 ∧ α i (h t') = β t' := by
  have hπ := Real.pi_pos
  set K : Fin n → Set ℝ := fun i => {t | t ∈ Ico 0 (2 * π) ∧ β t ∈ α i '' Icc 0 1} with hK
  have hcpt : ∀ i, IsCompact (α i '' Icc 0 1) := fun i => isCompact_Icc.image_of_continuousOn (hαc i)
  have off : ∀ i, ∀ w ∈ α i '' Icc 0 1, pt w ∉ U := by
    rintro i _ ⟨s, hs, rfl⟩
    exact hαU i s hs
  have halt : ∀ i j, i ≠ j → ∀ a ∈ K i \ K j, ∀ b ∈ K j \ K i, ∀ c ∈ K i \ K j, ∀ d ∈ K j \ K i,
      a < b → b < c → c < d → False := by
    intro i j hij a ha b hb c hc d hd hab hbc hcd
    have hin : ∀ {t i}, t ∈ K i → β t ∈ α i '' Icc 0 1 := fun h => h.2
    have hout : ∀ {t i j}, t ∈ K i \ K j → β t ∉ α j '' Icc 0 1 := fun h h' => h.2 ⟨h.1.1, h'⟩
    have hda : d < a + 2 * π := by linarith [hd.1.1.2, ha.1.1.1]
    rcases hnc i j hij with h | h | h | h
    · obtain ⟨sa, hsa, ea⟩ := hin ha.1
      obtain ⟨sc, hsc, ec⟩ := hin hc.1
      exact no_alternation hF (hαc i) (hαi i) (hαU i) (hcpt j) (off j) h hab hbc hcd hda hsa hsc
        (by rw [hβ, ea]) (by rw [hβ, ec]) (ea ▸ hout ha) (ec ▸ hout hc) (hβ b) (hβ d) (hin hb.1) (hin hd.1)
        (hout hb) (hout hd)
    · -- the other arc is not crossed: start one step later
      obtain ⟨sb, hsb, eb⟩ := hin hb.1
      obtain ⟨sd, hsd, ed⟩ := hin hd.1
      have hper : F (cpt (a + 2 * π)) = pt (β a) := by
        have : cpt (a + 2 * π) = cpt a := by
          show pt (cis (a + 2 * π)) = pt (cis a)
          rw [cis, cis]
          push_cast
          rw [add_mul]
          exact congrArg pt (Complex.exp_periodic _)
        rw [this, hβ]
      exact no_alternation hF (hαc j) (hαi j) (hαU j) (hcpt i) (off i) h (a := b) (b := c) (c := d)
        (d := a + 2 * π) hbc hcd hda (by linarith) hsb hsd (by rw [hβ, eb]) (by rw [hβ, ed]) (eb ▸ hout hb)
        (ed ▸ hout hd) (hβ c) hper (hin hc.1) (hin ha.1) (hout hc) (hout ha)
    · obtain ⟨s, hs, e⟩ := hin ha.1
      exact hout ha (h ⟨s, hs, e⟩)
    · obtain ⟨s, hs, e⟩ := hin hb.1
      exact hout hb (h ⟨s, hs, e⟩)
  obtain ⟨Z, hZ, hZK⟩ := one_of K (fun i t ht => ht.1) (fun t ht => by
    obtain ⟨i, hi⟩ := hcov t
    exact ⟨i, ht, hi⟩) halt
  set S : Set ℝ := {0, π, 2 * π} ∪ (Z ∩ Icc 0 (2 * π)) with hS
  have hSf : S.Finite := ((by simp : ({0, π, 2 * π} : Set ℝ).Finite)).union (hZ.inter_of_left _)
  -- the parameter along the arc `i` on `[p, q]`
  set par : Fin n → ℝ → ℝ := fun i t => Function.invFunOn (α i) (Icc 0 1) (β t) with hpar
  have par_spec : ∀ i t, β t ∈ α i '' Icc 0 1 → par i t ∈ Icc (0 : ℝ) 1 ∧ α i (par i t) = β t := fun i t ht =>
    ⟨Function.invFunOn_mem ht, Function.invFunOn_eq ht⟩
  have par_cont : ∀ i (I : Set ℝ), (∀ t ∈ I, β t ∈ α i '' Icc 0 1) → ContinuousOn (par i) I := by
    intro i I hI
    rw [continuousOn_iff_continuous_restrict]
    set e : Icc (0 : ℝ) 1 → α i '' Icc 0 1 := fun s => ⟨α i s, mem_image_of_mem _ s.2⟩ with he
    have hec : Continuous e := (hαc i).restrict.subtype_mk _
    have hebij : Function.Bijective e := by
      refine ⟨fun s s' h => Subtype.ext (hαi i s.2 s'.2 (congrArg Subtype.val h)), ?_⟩
      rintro ⟨w, s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
    have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    set E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e hebij) hec with hE
    have : (I.domRestrict (par i)) = fun t : I => ((E.symm ⟨β t, hI t t.2⟩ : Icc (0 : ℝ) 1) : ℝ) := by
      funext t
      have h1 := par_spec i t (hI t t.2)
      have h2 : E ⟨par i t, h1.1⟩ = ⟨β t, hI t t.2⟩ := Subtype.ext h1.2
      show par i t = _
      rw [← h2, E.symm_apply_apply]
    rw [this]
    exact continuous_subtype_val.comp (E.symm.continuous.comp
      ((hβc.comp continuous_subtype_val).subtype_mk _))
  have two : ∀ i (p q : ℝ), ∃ Z' : Set ℝ, Z'.Finite ∧ (q - p < 2 * π → (∀ t ∈ Icc p q, β t ∈ α i '' Icc 0 1) →
      ∀ u v, p ≤ u → v ≤ q → (∀ z ∈ Z', z ∉ Icc u v) → InjOn (par i) (Icc u v)) := by
    intro i p q
    by_cases h : q - p < 2 * π ∧ ∀ t ∈ Icc p q, β t ∈ α i '' Icc 0 1
    · obtain ⟨Z', hZ', h'⟩ := injective_off hF hβ (hαc i) (hαi i) (hαU i) h.1 (par_cont i _ h.2)
        (fun t ht => par_spec i t (h.2 t ht))
      exact ⟨Z', hZ', fun _ _ => h'⟩
    · exact ⟨∅, finite_empty, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Z2 hZ2 h2 using two
  set Q : Set ℝ := S ∪ ⋃ i, ⋃ p ∈ S, ⋃ q ∈ S, Z2 i p q with hQ
  refine ⟨Q, hSf.union (finite_iUnion fun i => hSf.biUnion fun p _ => hSf.biUnion fun q _ => hZ2 i p q),
    fun t ht htQ => ?_⟩
  have htS : t ∉ S := fun h => htQ (Or.inl h)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => htS (Or.inl (Or.inl h.symm))
  -- the gap of `S` around `t`
  obtain ⟨p, ⟨hpS, hpt⟩, hp⟩ : ∃ p, (p ∈ S ∧ p < t) ∧ ∀ s ∈ S, s < t → s ≤ p := by
    obtain ⟨p, hp, hmax⟩ := Set.exists_max_image {s | s ∈ S ∧ s < t} id (hSf.subset fun s hs => hs.1)
      ⟨0, Or.inl (Or.inl rfl), ht0⟩
    exact ⟨p, hp, fun s hs hst => hmax s ⟨hs, hst⟩⟩
  obtain ⟨q, ⟨hqS, htq⟩, hq⟩ : ∃ q, (q ∈ S ∧ t < q) ∧ ∀ s ∈ S, t < s → q ≤ s := by
    obtain ⟨q, hq, hmin⟩ := Set.exists_min_image {s | s ∈ S ∧ t < s} id (hSf.subset fun s hs => hs.1)
      ⟨2 * π, Or.inl (Or.inr (Or.inr rfl)), ht.2⟩
    exact ⟨q, hq, fun s hs hts => hmin s ⟨hs, hts⟩⟩
  have hS01 : ∀ s ∈ S, s ∈ Icc 0 (2 * π) := by
    rintro s ((rfl | rfl | h) | h)
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨hπ.le, by linarith⟩
    · rw [mem_singleton_iff.1 h]
      exact ⟨by linarith, le_rfl⟩
    · exact h.2
  have hqp : q - p < 2 * π := by
    have hπS : π ∈ S := Or.inl (Or.inr (Or.inl rfl))
    rcases lt_trichotomy t π with h | h | h
    · have := hq π hπS h
      linarith [(hS01 p hpS).1]
    · exact absurd (h ▸ hπS) htS
    · have := hp π hπS h
      linarith [(hS01 q hqS).2]
  obtain ⟨i, hi⟩ := hZK p q (hS01 p hpS).1 (hpt.trans htq) (hS01 q hqS).2 fun z hz h => by
    have hzS : z ∈ S := Or.inr ⟨hz, (hS01 p hpS).1.trans h.1.le, h.2.le.trans (hS01 q hqS).2⟩
    rcases lt_trichotomy z t with h' | h' | h'
    · exact (hp z hzS h').not_gt h.1
    · exact htS (h' ▸ hzS)
    · exact (hq z hzS h').not_gt h.2
  have hicl : ∀ s ∈ Icc p q, β s ∈ α i '' Icc 0 1 := by
    have h1 : Ioo p q ⊆ β ⁻¹' (α i '' Icc 0 1) := fun s hs => (hi hs).2
    have h3 := closure_minimal h1 ((hcpt i).isClosed.preimage hβc)
    rw [closure_Ioo (hpt.trans htq).ne] at h3
    exact h3
  -- a closed interval about `t` inside the gap, off the exceptional points
  have hopen : IsOpen (Ioo p q \ Z2 i p q) := isOpen_Ioo.sdiff (hZ2 i p q).isClosed
  have htZ : t ∈ Ioo p q \ Z2 i p q := ⟨⟨hpt, htq⟩, fun h => htQ (Or.inr (mem_iUnion.2 ⟨i, mem_iUnion₂.2
    ⟨p, hpS, mem_iUnion₂.2 ⟨q, hqS, h⟩⟩⟩))⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hopen t htZ
  set δ := r / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hI : Icc (t - δ) (t + δ) ⊆ Ioo p q \ Z2 i p q := fun s hs => hsub (by
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hs.1, hs.2])
  have hpu : p ≤ t - δ := (hI (left_mem_Icc.2 (by linarith))).1.1.le
  have hvq : t + δ ≤ q := (hI (right_mem_Icc.2 (by linarith))).1.2.le
  have hinj := h2 i p q hqp hicl (t - δ) (t + δ) hpu hvq (fun z hz h => (hI h).2 hz)
  have hsubI : Icc (t - δ) (t + δ) ⊆ Icc p q := Icc_subset_Icc hpu hvq
  have hcont : ContinuousOn (par i) (Icc (t - δ) (t + δ)) := par_cont i _ fun s hs => hicl s (hsubI hs)
  have hval : ∀ s ∈ Icc (t - δ) (t + δ), par i s ∈ Icc (0 : ℝ) 1 ∧ α i (par i s) = β s := fun s hs =>
    par_spec i s (hicl s (hsubI hs))
  have hmono := hcont.strictMonoOn_of_injOn_Icc' (by linarith) hinj
  refine ⟨δ, hδ0, i, par i, hcont.mono Ioo_subset_Icc_self,
    hmono.imp (fun h => h.mono Ioo_subset_Icc_self) (fun h => h.mono Ioo_subset_Icc_self), fun s hs => ?_⟩
  refine ⟨?_, (hval s (Ioo_subset_Icc_self hs)).2⟩
  have hl : t - δ ∈ Icc (t - δ) (t + δ) := left_mem_Icc.2 (by linarith)
  have hrr : t + δ ∈ Icc (t - δ) (t + δ) := right_mem_Icc.2 (by linarith)
  have hsc := Ioo_subset_Icc_self hs
  have b1 := (hval _ hl).1
  have b2 := (hval _ hrr).1
  rcases hmono with h | h
  · exact ⟨b1.1.trans_lt (h hl hsc hs.1), (h hsc hrr hs.2).trans_le b2.2⟩
  · exact ⟨b2.1.trans_lt (h hsc hrr hs.2), (h hl hsc hs.1).trans_le b1.2⟩

end IGBlueprint.PrintedIV.OneSidedCore
