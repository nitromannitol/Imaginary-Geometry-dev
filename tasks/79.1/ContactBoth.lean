import ForceImage

/-! # Node 79.1: the contacts of line 1 with both arcs of the old edge (igx-s4)

`LineOneArc`, `ContactGeom` and `LemmaO` of `ContactRoot`, `CutRoot`, `PocketRoot` see only the contacts of line 1
with the arc beyond the force mark. They are false: line 1 can wind once round the hole and touch the old edge on
the arc `(driver, force)`, one turn down, and the force mark of `J` can close there (igx-s1's reading). The restated
forms are `LineOneArcB`, `TouchOrderB`, `ContactGeomB`, `LemmaOB`; `ForceImageB` is proved.

In the lower case the two lines through `i tp`, `tp ∈ (driver, force)`, are line 2 (angle `d/χ`) and line 1 moved up
one turn (angle `r/χ`, since the edge heights drop by `r` per turn). Line 2 is now the line of smaller angle, the root
`x` is above `tp`, and the pocket is on the right: `PocketUsualLow` is the first conjunct of `n5_3`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical ComplexConjugate

/-- **The image of the force mark is the highest contact**, in plane coordinates: `a` is the line, `D` and `F` are the
driver and the force mark of `I`, `Jd` and `Jf` those of `J`. -/
theorem highest_contact {Φc : ℂ → ℂ} {a : ℝ → ℂ} {m M D F Jd Jf T s tp : ℝ}
    (hm : 0 < m) (hc' : ContinuousOn Φc (closedStrip m)) (hre' : ∀ w : ℂ, w.re ∈ Icc 0 m → 0 ≤ (Φc w).re)
    (hM' : ∀ w : ℂ, w.re ∈ Icc 0 m → |(Φc w).im - w.im| ≤ M) (hinj : InjOn Φc {w | w.re ∈ Ioo 0 m})
    (hpos : ∀ w : ℂ, w.re ∈ Ioo 0 m → 0 < (Φc w).re)
    (hsI : F - D ∈ Ioo 0 fullTurn) (hsJ : Jf - Jd ∈ Ioo 0 fullTurn) (hTI : T ∈ Ioo (0:ℝ) 1)
    (are : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ (a u).re) (ainj : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, a u = a v → u = v)
    (acont : ContinuousOn a (Icc 0 1)) (a0 : a 0 = (D:ℂ)*Complex.I)
    (hct : ∀ u ∈ Ioo (0:ℝ) 1, (a u).re = 0 →
      (a u).im ∈ Ioo F (D+fullTurn) ∨ (a u).im ∈ Ioo (D-fullTurn) (F-fullTurn))
    (val1 : ∀ y ∈ Icc Jd Jf, Φc ((y:ℂ)*Complex.I) ∈ {z : ℂ | z.re = 0 ∧ z.im ∈ Icc D F} ∨
      ∃ u ∈ Icc (0:ℝ) T, Φc ((y:ℂ)*Complex.I) = a u)
    (hdrv : Φc ((Jd:ℂ)*Complex.I) = a T)
    (avoid : ∀ w : ℂ, w.re ∈ Ioo 0 m → ∀ u ∈ Icc (0:ℝ) T, Φc w ≠ a u)
    (notconst : (∀ y ∈ Ioo Jd Jf, Φc ((y:ℂ)*Complex.I) = a T) → False)
    (ew : Φc ((Jf:ℂ)*Complex.I) = (tp:ℂ)*Complex.I) (htpI : tp ∈ Ioo F (D+fullTurn))
    (hs : s ∈ Ioc 0 T) (es : a s = Φc ((Jf:ℂ)*Complex.I)) :
    s < T ∧ ∀ u ∈ Icc (0:ℝ) T, ∀ y : ℝ, a u = (y:ℂ)*Complex.I → y ≤ tp := by
  have hJdf : Jd < Jf := by linarith [hsJ.1]
  have hdf : D < F := by linarith [hsI.1]
  have noI : ∀ w : ℂ, w.re ∈ Ioo 0 m → ∀ x : ℝ, Φc w ≠ (x:ℂ)*Complex.I := fun w hw x e => by
    have := hpos w hw
    rw [e] at this
    simp at this
  have hT1 : ∀ u ∈ Icc (0:ℝ) T, u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans hTI.2.le⟩
  have hrun : ∀ u ∈ Icc (0:ℝ) 1, True ∧ 0 ≤ (a u).re ∧ True := fun u hu => ⟨trivial, are u hu, trivial⟩
  have actc : ∀ u ∈ Icc (0:ℝ) T, (a u).re = 0 → a u = ((a u).im:ℂ)*Complex.I ∧
      ((u = 0 ∧ (a u).im = D) ∨ (0 < u ∧
        ((a u).im ∈ Ioo F (D+fullTurn) ∨ (a u).im ∈ Ioo (D-fullTurn) (F-fullTurn)))) := by
    intro u hu h0
    have e : a u = ((a u).im:ℂ)*Complex.I := by apply Complex.ext <;> simp [h0]
    refine ⟨e, ?_⟩
    rcases hu.1.lt_or_eq with h1 | h1
    · exact Or.inr ⟨h1, hct u ⟨h1, hu.2.trans_lt hTI.2⟩ h0⟩
    · refine Or.inl ⟨h1.symm, ?_⟩
      rw [← h1, a0]; simp
  have hcs : ∀ y : ℝ, (y:ℂ)*Complex.I ∈ closedStrip m := fun y => by
    refine ⟨?_, ?_⟩ <;> simp [hm.le]
  set S1 : Set ℂ := {z | z.re = 0 ∧ z.im ∈ Icc D F} with hS1
  set w0 : ℂ := Φc ((Jf:ℂ)*Complex.I) with hw0
  have ep : w0 = a s := es.symm
  have es : a s = w0 := es
  have mJ1 : Jf ∈ Icc Jd Jf := ⟨hJdf.le, le_rfl⟩
  have hsT1 : s ∈ Icc (0:ℝ) 1 := hT1 s ⟨hs.1.le, hs.2⟩
  obtain ⟨R, hR0⟩ := (isCompact_Icc.image_of_continuousOn acont).isBounded.exists_norm_le
  have aR : ∀ u ∈ Icc (0:ℝ) 1, |(a u).im| ≤ R := fun u hu =>
    (Complex.abs_im_le_norm _).trans (hR0 _ ⟨u, hu, rfl⟩)
  have R0 : 0 ≤ R := (abs_nonneg _).trans (aR 0 ⟨le_rfl, zero_le_one⟩)
  have acomp : ∀ u ∈ Icc (0:ℝ) T, IsCompact (a '' Icc 0 u) ∧ IsPreconnected (a '' Icc 0 u) ∧
      (∀ z ∈ a '' Icc 0 u, 0 ≤ z.re) := by
    intro u hu
    have h1 : Icc (0:ℝ) u ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (hT1 u hu).2
    refine ⟨isCompact_Icc.image_of_continuousOn (acont.mono h1), isPreconnected_Icc.image _ (acont.mono h1), ?_⟩
    rintro z ⟨v, hv, rfl⟩
    exact (hrun v (h1 hv)).2.1
  -- the image of the force mark is the highest contact
  have maxi : ∀ u ∈ Icc (0:ℝ) T, ∀ y : ℝ, a u = (y:ℂ)*Complex.I → y ≤ tp := by
    intro u hu y eu
    by_contra hy
    rw [not_le] at hy
    have h0 : (a u).re = 0 := by rw [eu]; simp
    have him : (a u).im = y := by rw [eu]; simp
    have yI : y ∈ Ioo F (D+fullTurn) := by
      rcases (actc u hu h0).2 with ⟨_, h⟩ | ⟨_, h | h⟩
      · exfalso; linarith [htpI.1]
      · exact him ▸ h
      · exfalso; linarith [htpI.1, h.2, hsI.1, hsI.2]
    rcases lt_trichotomy u s with hus | hus | hus
    · set B : ℝ := |Jf| + |M| + R + 1 with hB
      obtain ⟨U, H, Uc, Up, Ure, Ub, UH, hH, Uch⟩ := access hm hc' hre' hM' 1 (Or.inl rfl) Jf B
      obtain ⟨Cc, Cp, Cre⟩ := acomp u hu
      rw [← hw0, ew] at Ub
      have yR : y ≤ R := him ▸ (le_abs_self _).trans (aR u (hT1 u hu))
      have := abs_nonneg Jf
      have := abs_nonneg M
      obtain ⟨z, hzC, hzU⟩ := chords_right' Cc Cp Cre Uc Up Ure (α := D) (β := y) (s := tp) (e := H)
        ⟨0, ⟨le_rfl, hu.1⟩, a0⟩ ⟨u, ⟨hu.1, le_rfl⟩, eu⟩ Ub UH (by linarith [htpI.1]) hy
        (Or.inr (by linarith))
      obtain ⟨v, hv, ev⟩ := hzC
      have hvT : v ∈ Icc (0:ℝ) T := ⟨hv.1, hv.2.trans hu.2⟩
      rcases Uch z hzU with e | ⟨w, hw, _, e⟩ | e
      · rw [← hw0, ep, ← ev] at e
        have := ainj v (hT1 v hvT) s hsT1 e
        exact absurd (this ▸ hv.2) (not_le.2 hus)
      · exact avoid w hw v hvT (by rw [ev, e])
      · rw [one_mul, ← ev] at e
        linarith [(le_abs_self (a v).im).trans (aR v (hT1 v hvT))]
    · have : a u = w0 := by rw [hus, es]
      rw [eu, ew] at this
      exact hy.ne' (pt_mul_I_inj (congrArg pt this))
    · set K : Set ℂ := (fun y : ℝ => Φc ((y:ℂ)*Complex.I)) '' Icc Jd Jf with hK
      have Kp : IsPreconnected K := by
        refine isPreconnected_Icc.image _ (hc'.comp (Continuous.continuousOn (by fun_prop)) ?_)
        exact fun y _ => hcs y
      have hTmem : T ∈ Icc (0:ℝ) 1 := ⟨hTI.1.le, hTI.2.le⟩
      have S1c : IsClosed S1 := by
        refine IsClosed.inter (isClosed_eq Complex.continuous_re continuous_const) ?_
        exact isClosed_Icc.preimage Complex.continuous_im
      have c1 : IsClosed (S1 ∪ a '' Icc 0 u) := S1c.union (acomp u hu).1.isClosed
      have c2 : IsClosed (a '' Icc u T) :=
        (isCompact_Icc.image_of_continuousOn (acont.mono (Icc_subset_Icc hu.1 hTI.2.le))).isClosed
      have cov : K ⊆ (S1 ∪ a '' Icc 0 u) ∪ a '' Icc u T := by
        rintro z ⟨y', hy', rfl⟩
        rcases val1 y' hy' with h | ⟨v, hv, e⟩
        · exact Or.inl (Or.inl h)
        · rcases le_total v u with h | h
          · exact Or.inl (Or.inr ⟨v, ⟨hv.1, h⟩, e.symm⟩)
          · exact Or.inr ⟨v, ⟨h, hv.2⟩, e.symm⟩
      have n1 : (K ∩ (S1 ∪ a '' Icc 0 u)).Nonempty :=
        ⟨w0, ⟨Jf, mJ1, rfl⟩, Or.inr ⟨s, ⟨hs.1.le, hus.le⟩, es⟩⟩
      have n2 : (K ∩ a '' Icc u T).Nonempty :=
        ⟨a T, ⟨Jd, ⟨le_rfl, hJdf.le⟩, hdrv⟩, T, ⟨hu.2, le_rfl⟩, rfl⟩
      obtain ⟨z, ⟨y0, hy0, ey0⟩, hz1, v, hv, ev⟩ := isPreconnected_closed_iff.1 Kp _ _ c1 c2 cov n1 n2
      have hvT : v ∈ Icc (0:ℝ) T := ⟨hu.1.trans hv.1, hv.2⟩
      have hvu : v = u := by
        rcases hz1 with h | ⟨v', hv', ev'⟩
        · exfalso
          have h0' : (a v).re = 0 := by rw [ev]; exact h.1
          rcases (actc v hvT h0').2 with ⟨g, _⟩ | ⟨_, g⟩
          · exact absurd (g ▸ hv.1) (not_le.2 (lt_of_le_of_lt hs.1.le hus))
          · rw [ev] at g
            rcases g with g | g
            · linarith [g.1, h.2.2]
            · linarith [g.2, h.2.1, hsI.2]
        · have := ainj v' ⟨hv'.1, hv'.2.trans (hT1 u hu).2⟩ v (hT1 v hvT) (ev'.trans ev.symm)
          exact le_antisymm (this ▸ hv'.2) hv.1
      have hyu : Φc ((y0:ℂ)*Complex.I) = (y:ℂ)*Complex.I := by
        rw [← eu, ← hvu, ev]; exact ey0
      rcases hy0.2.lt_or_eq with h | h
      · have := edge_order hm hc' hre' hM' hinj hpos h hyu (hw0.symm.trans ew)
        exact absurd this (not_le.2 hy)
      · rw [h, ← hw0, ew] at hyu
        exact hy.ne (pt_mul_I_inj (congrArg pt hyu))
  -- and line 1 is there before the growth time
  have hsT : s < T := by
    refine lt_of_le_of_ne hs.2 fun hsT => ?_
    have hTmem : T ∈ Icc (0:ℝ) T := ⟨hTI.1.le, le_rfl⟩
    have haT : a T = (tp:ℂ)*Complex.I := by rw [← hsT, es, ew]
    have hd' : Φc ((Jd:ℂ)*Complex.I) = (tp:ℂ)*Complex.I := hdrv.trans haT
    have allc : ∀ y0 ∈ Ioo Jd Jf, Φc ((y0:ℂ)*Complex.I) = (tp:ℂ)*Complex.I := by
      intro y0 hy0
      have onI : ∀ P : ℝ, Φc ((y0:ℂ)*Complex.I) = (P:ℂ)*Complex.I → tp ≤ P := fun P e =>
        edge_order hm hc' hre' hM' hinj hpos hy0.1 hd' e
      rcases val1 y0 ⟨hy0.1.le, hy0.2.le⟩ with h | ⟨v, hv, ev⟩
      · exfalso
        have e : Φc ((y0:ℂ)*Complex.I) = ((Φc ((y0:ℂ)*Complex.I)).im:ℂ)*Complex.I := by
          apply Complex.ext <;> simp [h.1]
        linarith [onI _ e, h.2.2, htpI.1]
      rcases (hrun v (hT1 v hv)).2.1.lt_or_eq with hpv | h0
      swap
      · have e := (actc v hv h0.symm).1
        rw [ev, e]
        have h1 := onI _ (ev.trans e)
        have h2 := maxi v hv _ e
        rw [le_antisymm h2 h1]
      exfalso
      have hvlt : v < T := by
        refine lt_of_le_of_ne hv.2 fun h => ?_
        rw [h, haT] at hpv
        simp at hpv
      set B : ℝ := |Jd| + |y0| + |M| + R + |tp| + |D| + 1 with hB
      have := abs_nonneg Jd
      have := abs_nonneg y0
      have := abs_nonneg M
      have := abs_nonneg tp
      have := abs_nonneg D
      obtain ⟨U, H, Uc, Up, Ure, Ub, UH, hH, Uch⟩ := access hm hc' hre' hM' 1 (Or.inl rfl) y0 B
      obtain ⟨N0, L, Dc, Dp, Dre, Db, DL, hL, Dch⟩ := access hm hc' hre' hM' (-1) (Or.inr rfl) Jd B
      obtain ⟨Cc, Cp, Cre⟩ := acomp v hv
      rw [hd'] at Db
      have Cp' : IsPreconnected (a '' Icc 0 v ∪ U) :=
        IsPreconnected.union (a v) ⟨v, ⟨hv.1, le_rfl⟩, rfl⟩ (ev ▸ Ub) Cp Up
      obtain ⟨z, hzC, hzD⟩ := chords_right' (C := a '' Icc 0 v ∪ U) (N := N0) (Cc.union Uc) Cp'
        (fun z hz => hz.elim (Cre z) (Ure z)) Dc Dp Dre (α := D) (β := H) (s := tp) (e := L)
        (Or.inl ⟨0, ⟨le_rfl, hv.1⟩, a0⟩) (Or.inr UH) Db DL (by linarith [htpI.1])
        (by linarith [le_abs_self tp]) (Or.inl (by linarith [neg_abs_le D]))
      rcases hzC with ⟨v', hv', ev'⟩ | hzU
      · have hv'T : v' ∈ Icc (0:ℝ) T := ⟨hv'.1, hv'.2.trans hv.2⟩
        rcases Dch z hzD with e | ⟨w, hw, _, e⟩ | e
        · rw [hd', ← haT, ← ev'] at e
          have := ainj v' (hT1 v' hv'T) T ⟨hTI.1.le, hTI.2.le⟩ e
          exact absurd (this ▸ hv'.2) (not_le.2 hvlt)
        · exact avoid w hw v' hv'T (by rw [ev', e])
        · rw [← ev'] at e
          linarith [(neg_abs_le (a v').im), aR v' (hT1 v' hv'T)]
      · refine paths_apart hM' hinj hy0.1 (B := B) (by linarith) ?_ ?_ ?_ ⟨le_rfl, hm.le⟩ (Dch z hzD) (Uch z hzU)
        · intro w hw
          rw [hd']
          exact noI w hw tp
        · intro w hw
          rw [ev]
          exact avoid w hw v hv
        · rw [hd', ev]
          intro e
          rw [← e] at hpv
          simp at hpv
    refine notconst fun y hy => ?_
    rw [allc y hy, ← haT]
  exact ⟨hsT, maxi⟩

/-- The equivariant map of `J`'s strip commutes with the periods. -/
theorem reads_period {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) {Φ Φc : ℂ → ℂ} (h : Closes I J Φ Φc)
    (hmaps : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip) :
    ∀ w ∈ J.openStrip, ∀ k : ℤ, Φc (w + (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) = Φc w + (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  set τ : ℂ := 2*(Real.pi:ℂ)*Complex.I with hτ
  have hτ0 : τ ≠ 0 := Complex.two_pi_I_ne_zero
  have oc : ∀ w ∈ J.openStrip, w ∈ closedStrip J.modulus := fun w hw => ⟨hw.1.le, hw.2.le⟩
  have hsh : ∀ w ∈ J.openStrip, ∀ k : ℤ, w + (k:ℂ)*τ ∈ J.openStrip := by
    intro w hw k
    show (w + (k:ℂ)*τ).re ∈ Ioo 0 J.modulus
    have : (w + (k:ℂ)*τ).re = w.re := by simp [hτ]
    rw [this]; exact hw
  have hin : ∀ w ∈ J.openStrip, Φc w ∈ I.openStrip := fun w hw => by rw [h.eq hw]; exact hmaps w hw
  have per : ∀ w ∈ J.openStrip, ∀ k : ℤ, Φc (w + (k:ℂ)*τ) = Φc w + (k:ℂ)*τ := by
    intro w0 hw0 k
    have hex : ∀ w ∈ J.openStrip, ∃ n : ℤ, Φc (w + (k:ℂ)*τ) = Φc w + (n:ℂ)*τ := by
      intro w hw
      refine logPoint_eq hI (hin _ (hsh w hw k)) (hin w hw) ?_
      rw [h.comm _ (oc _ (hsh w hw k)), h.comm _ (oc w hw), logPoint_shift]
    set d : ℂ → ℝ := fun w => ((Φc (w + (k:ℂ)*τ) - Φc w)/τ).re with hd
    have hdn : ∀ w ∈ J.openStrip, ∀ n : ℤ, Φc (w + (k:ℂ)*τ) = Φc w + (n:ℂ)*τ → d w = n := by
      intro w _ n e
      show ((Φc (w + (k:ℂ)*τ) - Φc w)/τ).re = n
      rw [e, add_sub_cancel_left, mul_div_cancel_right₀ _ hτ0]
      simp
    have cO : ContinuousOn Φc J.openStrip := h.cont.mono oc
    have dc : ContinuousOn d J.openStrip := by
      refine Complex.continuous_re.comp_continuousOn (ContinuousOn.div_const (ContinuousOn.sub ?_ cO) τ)
      exact cO.comp (Continuous.continuousOn (by fun_prop)) fun w hw => hsh w hw k
    have conn : IsPreconnected J.openStrip := by
      have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
      rw [this]
      exact ((convex_Ioo 0 J.modulus).linear_preimage Complex.reLm).isPreconnected
    obtain ⟨n, hn⟩ := hex w0 hw0
    have all : ∀ w ∈ J.openStrip, Φc (w + (k:ℂ)*τ) = Φc w + (n:ℂ)*τ := by
      intro w hw
      obtain ⟨n', hn'⟩ := hex w hw
      have : n' = n := by
        by_contra hne
        have img := conn.image d dc
        have i1 : (n:ℝ) ∈ d '' J.openStrip := ⟨w0, hw0, hdn w0 hw0 n hn⟩
        have i2 : (n':ℝ) ∈ d '' J.openStrip := ⟨w, hw, hdn w hw n' hn'⟩
        have half : ∀ z : ℤ, (z:ℝ) + 1/2 ∈ d '' J.openStrip → False := by
          rintro z ⟨v, hv, ev⟩
          obtain ⟨j, hj⟩ := hex v hv
          rw [hdn v hv j hj] at ev
          have e2 : (2*j : ℤ) = 2*z+1 := by
            exact_mod_cast (show (2:ℝ)*j = 2*z+1 by linarith)
          omega
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · refine half n' (img.Icc_subset i2 i1 ⟨by linarith, ?_⟩)
          have : (n':ℝ) + 1 ≤ n := by exact_mod_cast hlt
          linarith
        · refine half n (img.Icc_subset i1 i2 ⟨by linarith, ?_⟩)
          have : (n:ℝ) + 1 ≤ n' := by exact_mod_cast hlt
          linarith
      rw [hn', this]
    have iter : ∀ j : ℕ, Φc (w0 + ((j*k : ℤ):ℂ)*τ) = Φc w0 + ((j*n : ℤ):ℂ)*τ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have e1 : w0 + (((j+1 : ℕ)*k : ℤ):ℂ)*τ = (w0 + ((j*k : ℤ):ℂ)*τ) + (k:ℂ)*τ := by push_cast; ring
        rw [e1, all _ (hsh w0 hw0 _), ih]; push_cast; ring
    obtain ⟨M, hM⟩ := h.near
    have imτ : ∀ z : ℤ, ((z:ℂ)*τ).im = (z:ℝ)*(2*Real.pi) := fun z => by simp [hτ]
    have hnk : n = k := by
      by_contra hne
      have h1 : (1:ℝ) ≤ |(n:ℝ) - k| := by
        have : (1:ℤ) ≤ |n - k| := Int.one_le_abs (sub_ne_zero.2 hne)
        exact_mod_cast this
      obtain ⟨j, hj⟩ := exists_nat_gt (|M| + |(Φc w0).im - w0.im|)
      have h2 := hM _ (oc _ (hsh w0 hw0 (j*k)))
      rw [iter j, Complex.add_im, Complex.add_im, imτ, imτ] at h2
      have h3 : |(j:ℝ)*(2*Real.pi)*((n:ℝ)-k)| ≤ |M| + |(Φc w0).im - w0.im| := by
        have e : (j:ℝ)*(2*Real.pi)*((n:ℝ)-k) = ((Φc w0).im + ((j*n : ℤ):ℝ)*(2*Real.pi)
            - (w0.im + ((j*k : ℤ):ℝ)*(2*Real.pi))) - ((Φc w0).im - w0.im) := by push_cast; ring
        rw [e]
        exact (abs_sub _ _).trans (add_le_add (h2.trans (le_abs_self M)) le_rfl)
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (j:ℝ)*(2*Real.pi) by positivity)] at h3
      have h4 : (j:ℝ) ≤ (j:ℝ)*(2*Real.pi)*|(n:ℝ)-k| := by
        have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
        have : (1:ℝ) ≤ 2*Real.pi*|(n:ℝ)-k| := by
          nlinarith [Real.pi_gt_three]
        nlinarith
      linarith
    rw [all w0 hw0, hnk]
  exact per

/-- **The boundary of the grown cut, both arcs.** -/
def ForceImageB (p : PairParameters) : Prop :=
  ∀ I J : AnnularCut, Good p I → J.marked → J.separated → ∀ (A : Curve) (T : ℝ), A.Simple → A.start = I.start false →
    A.trace ⊆ I.strip ∪ I.base →
    (∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → ∃ y : ℝ,
      (y ∈ Ioo I.force (I.driver+fullTurn) ∨ y ∈ Ioo (I.driver-fullTurn) (I.force-fullTurn)) ∧
        A.run t = pt ((y:ℂ)*Complex.I)) →
    GrownAt I A T J → ∀ Φ, Reads I (A.part 0 T) J Φ → ∀ Φc, Closes I J Φ Φc →
      Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I → (Φc ((J.force:ℂ)*Complex.I)).re = 0 →
        (∃ tp ∈ Ioo I.force (I.driver+fullTurn), Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I ∧
          (∃ s ∈ Ioo 0 T, A.run s = pt ((tp:ℂ)*Complex.I)) ∧
          ∀ u ∈ Icc 0 T, ∀ y : ℝ, A.run u = pt ((y:ℂ)*Complex.I) → y ≤ tp) ∨
        ∃ tp ∈ Ioo I.driver I.force, Φc ((J.force:ℂ)*Complex.I) = (tp:ℂ)*Complex.I ∧
          (∃ s ∈ Ioo 0 T, A.run s = pt (((tp - fullTurn : ℝ):ℂ)*Complex.I)) ∧
          ∀ u ∈ Icc 0 T, ∀ y : ℝ, A.run u = pt ((y:ℂ)*Complex.I) → tp - fullTurn ≤ y

theorem forceImageB (p : PairParameters) : ForceImageB p := by
  intro I J hI hJ hJs A T hAs hA0 hAt hct hG Φ hR Φc hcl hne hre
  have hIm : I.marked := hI.1
  have hsI : I.force - I.driver ∈ Ioo 0 fullTurn := hI.2.1
  have hsJ : J.force - J.driver ∈ Ioo 0 fullTurn := hJs
  obtain ⟨hTI, hstub, -⟩ := hG
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨M, hM0⟩ := hcl.near
  have hdf : I.driver < I.force := by linarith [hsI.1]
  have hJdf : J.driver < J.force := by linarith [hsJ.1]
  -- the line in strip coordinates
  set a : ℝ → ℂ := fun u => value (A.run u) with ha
  have hrun : ∀ u ∈ Icc (0:ℝ) 1, A.run u = pt (a u) ∧ 0 ≤ (a u).re ∧ (a u).re < I.modulus := by
    intro u hu
    have h1 : A.run u ∈ I.strip ∪ I.base := hAt ⟨u, hu, rfl⟩
    rcases h1 with ⟨z, hz, ez⟩ | ⟨z, hz, ez⟩
    · have e : a u = z := by show value (A.run u) = z; rw [← ez]; rfl
      rw [e]; exact ⟨ez.symm, hz.1.le, hz.2⟩
    · have e : a u = z := by show value (A.run u) = z; rw [← ez]; rfl
      rw [e]
      have hz0 : z.re = 0 := hz
      exact ⟨ez.symm, hz0.ge, hz0.le.trans_lt hIm.2.2.2.1⟩
  have hT1 : ∀ u ∈ Icc (0:ℝ) T, u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans hTI.2.le⟩
  have ainj : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, a u = a v → u = v := fun u hu v hv e =>
    hAs hu hv (by rw [(hrun u hu).1, (hrun v hv).1, e])
  have acont : ContinuousOn a (Icc 0 1) := by
    intro u hu
    have h1 : ContinuousAt value (A.run u) := by
      rw [(hrun u hu).1]; exact IGBlueprint.Lib.N1_1.continuousAt_value _
    exact (h1.comp (N17_2Window.continuous_run A).continuousAt).continuousWithinAt
  have a0 : a 0 = (I.driver:ℂ)*Complex.I := by
    show value (A.run 0) = _
    rw [show A.run 0 = I.start false from hA0]
    rfl
  -- the two limit arcs
  have hcs : ∀ y : ℝ, (y:ℂ)*Complex.I ∈ closedStrip J.modulus := fun y => by
    refine ⟨?_, ?_⟩ <;> simp [hm.le]
  have lim : ∀ (y : ℝ) (z : ℂ), Tendsto Φ (𝓝[J.openStrip] ((y:ℂ)*Complex.I)) (𝓝 z) → Φc ((y:ℂ)*Complex.I) = z := by
    intro y z hz
    have hne' : (𝓝[J.openStrip] ((y:ℂ)*Complex.I)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [strip_closure hm]; exact hcs y)
    have h1 : Tendsto Φc (𝓝[J.openStrip] ((y:ℂ)*Complex.I)) (𝓝 (Φc ((y:ℂ)*Complex.I))) :=
      (hcl.cont _ (hcs y)).mono_left (nhdsWithin_mono _ fun w hw => ⟨hw.1.le, hw.2.le⟩)
    exact tendsto_nhds_unique (h1.congr' (eventuallyEq_nhdsWithin_of_eqOn hcl.eq)) hz
  set F : Curve := A.part 0 T with hF
  have Ftr : F.trace = A.run '' Icc 0 T := N47_3Fin.trace_part A le_rfl hTI.1.le hTI.2.le
  have Fst : F.start = pt ((I.driver:ℂ)*Complex.I) := by
    rw [hF, IGBlueprint.Lib.N1_1J.part_start]; exact hA0
  have Ffin : F.finish = pt (a T) := by
    rw [hF, IGBlueprint.Lib.N1_1J.part_finish]; exact (hrun T ⟨hTI.1.le, hTI.2.le⟩).1
  have Ffinite : ∀ x ∈ F.trace, ∃ u ∈ Icc (0:ℝ) T, x = pt (a u) := by
    rw [Ftr]
    rintro x ⟨u, hu, rfl⟩
    exact ⟨u, hu, (hrun u (hT1 u hu)).1⟩
  have atInf : ∀ (f : ℂ → ℂ), Continuous f → ∀ K : Set Sph, (∀ x ∈ K, ∃ z : ℂ, x = pt z) →
      ContinuousOn (atInfinity f) K := by
    intro f hf K hK x hx
    obtain ⟨z, rfl⟩ := hK x hx
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (atInfinity f ∘ (pt : ℂ → Sph)) z :=
      (OnePoint.continuous_coe.comp hf).continuousAt
    exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 h1
  -- a segment of the old edge, joined to a curve which starts at its end
  have seg : ∀ (x y : ℝ) (E : Curve), E.start = pt ((y:ℂ)*Complex.I) → ∀ q ∈
      ((((linePiece x y).map (atInfinity fun z => z*Complex.I))).join E).trace,
      (∃ t ∈ uIcc x y, q = pt ((t:ℂ)*Complex.I)) ∨ q ∈ E.trace := by
    intro x y E hE q hq
    have lf : ∀ q ∈ (linePiece x y).trace, ∃ z : ℂ, q = pt z := by
      rw [IGBlueprint.Lib.N46_1.trace_linePiece]
      rintro q ⟨u, rfl⟩
      exact ⟨_, rfl⟩
    have lc := atInf (fun z => z*Complex.I) (by fun_prop) _ lf
    have h1 : ((linePiece x y).map (atInfinity fun z => z*Complex.I)).finish = E.start := by
      rw [N62_6Fin.finish_map' lc, IGBlueprint.Lib.N7_4.linePiece_finish, hE]
      rfl
    rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join h1, N62_6Fin.trace_map' lc,
      IGBlueprint.Lib.N46_1.trace_linePiece] at hq
    rcases hq with ⟨_, ⟨u, rfl⟩, rfl⟩ | hq
    · refine Or.inl ⟨x + (u:ℝ)*(y-x), ?_, rfl⟩
      have h2 : x + (u:ℝ)*(y-x) ∈ segment ℝ x y := by
        rw [segment_eq_image']
        exact ⟨u, u.2, by simp⟩
      rwa [segment_eq_uIcc] at h2
    · exact Or.inr hq
  set S1 : Set ℂ := {z | z.re = 0 ∧ z.im ∈ Icc I.driver I.force} with hS1
  have val1 : ∀ y ∈ Icc J.driver J.force, Φc ((y:ℂ)*Complex.I) ∈ S1 ∨
      ∃ u ∈ Icc (0:ℝ) T, Φc ((y:ℂ)*Complex.I) = a u := by
    intro y hy
    obtain ⟨z, hz, hz'⟩ := hR.2.2.2.2.1 y hy
    rw [lim y z hz']
    rcases seg I.force I.driver F Fst (pt z) hz with ⟨t, ht, e⟩ | h
    · left
      rw [OnePoint.coe_injective e]
      rw [uIcc_of_ge hdf.le] at ht
      exact ⟨by simp, by simpa using ht⟩
    · obtain ⟨u, hu, e⟩ := Ffinite _ h
      exact Or.inr ⟨u, hu, OnePoint.coe_injective e⟩
  have val2 : ∀ y ∈ Icc J.force (J.driver+fullTurn), (∃ t ∈ Icc I.force (I.driver+fullTurn),
        Φc ((y:ℂ)*Complex.I) = (t:ℂ)*Complex.I) ∨
      ∃ u ∈ Icc (0:ℝ) T, Φc ((y:ℂ)*Complex.I) = a u + (fullTurn:ℂ)*Complex.I := by
    intro y hy
    obtain ⟨z, hz, hz'⟩ := hR.2.2.2.2.2 y hy
    rw [lim y z hz']
    have dc := atInf (deck 1) (by unfold deck; fun_prop) F.trace
      (fun x hx => by obtain ⟨u, _, e⟩ := Ffinite x hx; exact ⟨_, e⟩)
    have hE : (liftShift F 1).start = pt (((I.driver+fullTurn : ℝ) : ℂ)*Complex.I) := by
      show (F.map (atInfinity (deck 1))).start = _
      rw [N62_6Fin.start_map' dc, Fst]
      show pt (deck 1 ((I.driver:ℂ)*Complex.I)) = _
      unfold deck
      congr 1
      push_cast; ring
    rcases seg I.force (I.driver+fullTurn) (liftShift F 1) hE (pt z) hz with ⟨t, ht, e⟩ | h
    · left
      rw [uIcc_of_le (by linarith [hsI.2])] at ht
      exact ⟨t, ht, OnePoint.coe_injective e⟩
    · right
      change pt z ∈ (F.map (atInfinity (deck 1))).trace at h
      rw [N62_6Fin.trace_map' dc] at h
      obtain ⟨x, hx, e⟩ := h
      obtain ⟨u, hu, rfl⟩ := Ffinite x hx
      refine ⟨u, hu, ?_⟩
      have h1 : deck 1 (a u) = z := OnePoint.coe_injective e
      rw [← h1]; unfold deck; push_cast; ring
  have hdrv : Φc ((J.driver:ℂ)*Complex.I) = a T := by
    have h1 := hR.2.2.2.1
    rw [Ffin] at h1
    exact lim _ _ h1
  -- the data of the paths
  have hc' : ContinuousOn Φc {w | w.re ∈ Icc 0 J.modulus} := hcl.cont
  have hre' : ∀ w : ℂ, w.re ∈ Icc 0 J.modulus → 0 ≤ (Φc w).re := fun w hw => (hcl.maps w hw).1
  have hM' : ∀ w : ℂ, w.re ∈ Icc 0 J.modulus → |(Φc w).im - w.im| ≤ M := hM0
  have hmaps : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip := fun w hw => (hR.2.1 w hw).1
  have hinj := reads_inj hIm hJ hcl hmaps
  have hpos : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → 0 < (Φc w).re := by
    intro w hw
    have hw' : w ∈ J.openStrip := hw
    rw [hcl.eq hw']
    exact (hmaps w hw').1
  -- the line, read by `I`, lies on the stub of `J`
  have acs : ∀ u ∈ Icc (0:ℝ) T, a u ∈ closedStrip I.modulus := fun u hu =>
    ⟨(hrun u (hT1 u hu)).2.1, (hrun u (hT1 u hu)).2.2.le⟩
  have onstub : ∀ u ∈ Icc (0:ℝ) T, I.logPoint (a u) ∈ J.stub.trace := by
    intro u hu
    have gc : ContinuousOn (I.logPoint ∘ value) F.trace := by
      have h1 : F.trace ⊆ pt '' closedStrip I.modulus := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Ffinite x hx
        exact ⟨_, acs v hv, rfl⟩
      refine ContinuousOn.mono ?_ h1
      have hind : IsInducing (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isInducing
      rw [hind.continuousOn_image_iff]
      exact (logPoint_cont hIm).congr fun w _ => rfl
    have hj : I.stub.finish = (phys I F).start := by
      show I.stub.finish = (F.map (I.logPoint ∘ value)).start
      rw [N62_6Fin.start_map' gc, Fst]
      exact hIm.2.2.2.2.2.1.symm
    rw [hstub, IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj]
    refine Or.inr ?_
    show _ ∈ (F.map (I.logPoint ∘ value)).trace
    rw [N62_6Fin.trace_map' gc]
    refine ⟨pt (a u), ?_, rfl⟩
    rw [Ftr]
    exact ⟨u, hu, (hrun u (hT1 u hu)).1⟩
  have inreg : ∀ w ∈ J.openStrip, J.logPoint w ∉ J.stub.trace := by
    intro w hw h
    have h1 := (logPoint_mem hJ hw).2
    exact h1 fun h2 => (connectedComponentIn_subset _ _ h2) h
  have hpole : pole ∉ J.stub.trace := by
    intro h
    have hw : ((J.modulus/2 : ℝ) : ℂ) ∈ J.openStrip := by
      show ((J.modulus/2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus
      rw [Complex.ofReal_re]; constructor <;> linarith
    refine (logPoint_mem hJ hw).2 ?_
    show _ ∈ (connectedComponentIn J.stub.traceᶜ pole)ᶜ
    rw [connectedComponentIn_eq_empty (show pole ∉ J.stub.traceᶜ from fun h' => h' h)]
    simp
  have avoid : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → ∀ u ∈ Icc (0:ℝ) T, Φc w ≠ a u := by
    intro w hw u hu e
    have hw' : w ∈ J.openStrip := hw
    refine inreg w hw' ?_
    rw [← hcl.comm w ⟨hw.1.le, hw.2.le⟩, e]
    exact onstub u hu
  have noI : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → ∀ x : ℝ, Φc w ≠ (x:ℂ)*Complex.I := fun w hw x e => by
    have := hpos w hw
    rw [e] at this
    simp at this
  have are : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ (a u).re := fun u hu => (hrun u hu).2.1
  have ct : ∀ u ∈ Ioo (0:ℝ) 1, (a u).re = 0 →
      (a u).im ∈ Ioo I.force (I.driver+fullTurn) ∨ (a u).im ∈ Ioo (I.driver-fullTurn) (I.force-fullTurn) := by
    intro u hu h0
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
    have hb : A.run u ∈ I.base := by
      rw [(hrun u hu').1]; exact ⟨a u, h0, rfl⟩
    obtain ⟨y, hy, ey⟩ := hct u hu hb
    have : a u = (y:ℂ)*Complex.I := by show value (A.run u) = _; rw [ey]; rfl
    have : (a u).im = y := by rw [this]; simp
    rw [this]; exact hy
  have noK : (∀ y ∈ Ioo J.driver J.force, Φc ((y:ℂ)*Complex.I) = a T) → ∀ x y : ℝ, x < y →
      (∀ z ∈ Ioo x y, Φc ((z:ℂ)*Complex.I) = a T) → False := by
    intro _ x y hxy h
    have hstub' := onstub T ⟨hTI.1.le, le_rfl⟩
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : I.logPoint (a T) = pole => hpole (h ▸ hstub'))
    refine not_const_edge hJ c hxy fun z hz => ?_
    rw [← hcl.comm _ (hcs z), h z hz]
    exact hc.symm
  set w0 : ℂ := Φc ((J.force:ℂ)*Complex.I) with hw0
  set tp : ℝ := w0.im with htp
  have ew : w0 = (tp:ℂ)*Complex.I := by apply Complex.ext <;> simp [hre, htp]
  have htpf : tp ≠ I.force := fun e => hne (by rw [ew, e])
  have mJ1 : J.force ∈ Icc J.driver J.force := ⟨hJdf.le, le_rfl⟩
  have mJ2 : J.force ∈ Icc J.force (J.driver+fullTurn) := ⟨le_rfl, by linarith [hsJ.2]⟩
  have hf : (0:ℝ) < fullTurn := by linarith [hsI.1, hsI.2]
  have contact : ∀ u ∈ Icc (0:ℝ) T, (a u).re = 0 → (u = 0 ∧ (a u).im = I.driver) ∨
      (0 < u ∧ ((a u).im ∈ Ioo I.force (I.driver+fullTurn) ∨
        (a u).im ∈ Ioo (I.driver-fullTurn) (I.force-fullTurn))) := by
    intro u hu h0
    rcases hu.1.lt_or_eq with h1 | h1
    · exact Or.inr ⟨h1, ct u ⟨h1, hu.2.trans_lt hTI.2⟩ h0⟩
    · refine Or.inl ⟨h1.symm, ?_⟩
      rw [← h1, a0]; simp
  have two : (tp ∈ Ioo I.force (I.driver+fullTurn) ∧ ∃ s ∈ Ioc 0 T, a s = w0) ∨
      (tp ∈ Ioo I.driver I.force ∧ ∃ s ∈ Ioc 0 T, a s = w0 - (fullTurn:ℂ)*Complex.I) := by
    have h1 := val1 J.force mJ1
    rw [← hw0] at h1
    have h2 := val2 J.force mJ2
    rw [← hw0] at h2
    have lower : ∀ v ∈ Icc (0:ℝ) T, w0 = a v + (fullTurn:ℂ)*Complex.I →
        (a v).re = 0 ∧ (a v).im = tp - fullTurn := by
      intro v _ e
      have h3 := congrArg Complex.re e
      have h4 := congrArg Complex.im e
      rw [hre] at h3
      simp at h3 h4
      exact ⟨by linarith, by rw [htp]; linarith⟩
    have same : ∀ s : ℝ, w0 = a s → (a s).re = 0 ∧ (a s).im = tp := fun s e => by
      rw [← e]; exact ⟨hre, htp.symm⟩
    rcases h1 with h1 | ⟨s, hs, es⟩
    · have h1' : tp ∈ Icc I.driver I.force := h1.2
      have htpl : tp < I.force := lt_of_le_of_ne h1'.2 htpf
      rcases h2 with ⟨t, ht, e⟩ | ⟨v, hv, e⟩
      · exfalso
        have : tp = t := by rw [htp, e]; simp
        linarith [ht.1]
      · obtain ⟨h0, him⟩ := lower v hv e
        rcases contact v hv h0 with ⟨_, g⟩ | ⟨g, g' | g'⟩
        · exfalso; linarith [hsI.2]
        · exfalso; linarith [g'.1]
        · refine Or.inr ⟨⟨by linarith [g'.1], htpl⟩, v, ⟨g, hv.2⟩, ?_⟩
          rw [e]; ring
    · obtain ⟨s0, sim⟩ := same s es
      rcases h2 with ⟨t, ht, e⟩ | ⟨v, hv, e⟩
      · have et : tp = t := by rw [htp, e]; simp
        rcases contact s hs s0 with ⟨_, g⟩ | ⟨g, g' | g'⟩
        · exfalso; linarith [ht.1, hsI.1]
        · exact Or.inl ⟨sim ▸ g', s, ⟨g, hs.2⟩, es.symm⟩
        · exfalso; linarith [ht.1, g'.2]
      · exfalso
        obtain ⟨v0, vim⟩ := lower v hv e
        rcases contact s hs s0 with ⟨_, g⟩ | ⟨_, g | g⟩ <;>
          rcases contact v hv v0 with ⟨_, g'⟩ | ⟨_, g' | g'⟩ <;>
          (try have := g.1) <;> (try have := g.2) <;> (try have := g'.1) <;> (try have := g'.2) <;>
          linarith [hsI.1, hsI.2]
  rcases two with ⟨htpI, s, hs, es⟩ | ⟨htpI, s, hs, es⟩
  · have notconst : (∀ y ∈ Ioo J.driver J.force, Φc ((y:ℂ)*Complex.I) = a T) → False := fun h =>
      noK h J.driver J.force hJdf h
    obtain ⟨hsT, maxi⟩ := highest_contact (M := M) hm hc' hre' hM' hinj hpos hsI hsJ hTI are ainj acont a0 ct val1
      hdrv avoid notconst ew htpI hs es
    have hsT1 : s ∈ Icc (0:ℝ) 1 := hT1 s ⟨hs.1.le, hs.2⟩
    refine Or.inl ⟨tp, htpI, ew, ⟨s, ⟨hs.1, hsT⟩, ?_⟩, fun u hu y e => ?_⟩
    · rw [(hrun s hsT1).1, es, ew]
    · refine maxi u hu y ?_
      show value (A.run u) = _
      rw [e]; rfl
  · -- the mirror image
    have per : ∀ y : ℝ, Φc (((y - fullTurn : ℝ) : ℂ)*Complex.I) = Φc ((y:ℂ)*Complex.I) - (fullTurn:ℂ)*Complex.I := by
      have hin : ∀ w ∈ J.openStrip, ∀ k : ℤ, w + (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) ∈ J.openStrip := by
        intro w hw k
        show (w + (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)).re ∈ Ioo 0 J.modulus
        have : (w + (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)).re = w.re := by simp
        rw [this]; exact hw
      have hin' : ∀ w ∈ closedStrip J.modulus, w + ((-1:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) ∈ closedStrip J.modulus := by
        intro w hw
        have : (w + ((-1:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)).re = w.re := by simp
        exact ⟨this ▸ hw.1, this ▸ hw.2⟩
      have eq : EqOn (fun w => Φc (w + ((-1:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)))
          (fun w => Φc w + ((-1:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)) (closedStrip J.modulus) := by
        refine EqOn.of_subset_closure (s := J.openStrip)
          (fun w hw => reads_period hIm hJ hcl hmaps w hw (-1))
          (hcl.cont.comp (Continuous.continuousOn (by fun_prop)) hin') (hcl.cont.add continuousOn_const)
          (fun w hw => ⟨hw.1.le, hw.2.le⟩) (by rw [strip_closure hm])
      intro y
      have h3 := eq (hcs y)
      have e1 : (((y - fullTurn : ℝ) : ℂ)*Complex.I) = (y:ℂ)*Complex.I + ((-1:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
        unfold fullTurn; push_cast; ring
      have e2 : Φc ((y:ℂ)*Complex.I) - (fullTurn:ℂ)*Complex.I
          = Φc ((y:ℂ)*Complex.I) + ((-1:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
        unfold fullTurn; push_cast; ring
      rw [e1, e2]; exact h3
    set Ψ : ℂ → ℂ := fun w => conj (Φc (conj w)) with hΨ
    set b : ℝ → ℂ := fun u => conj (a u) with hb
    have edge : ∀ y : ℝ, Ψ ((y:ℂ)*Complex.I) = conj (Φc (((-y:ℝ):ℂ)*Complex.I)) := fun y => by
      show conj (Φc (conj ((y:ℂ)*Complex.I))) = _
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf
    have mem : ∀ w ∈ closedStrip J.modulus, conj w ∈ closedStrip J.modulus := fun w hw => by
      exact ⟨by rw [Complex.conj_re]; exact hw.1, by rw [Complex.conj_re]; exact hw.2⟩
    have hc2 : ContinuousOn Ψ (closedStrip J.modulus) :=
      Complex.continuous_conj.comp_continuousOn (hcl.cont.comp Complex.continuous_conj.continuousOn mem)
    have hre2 : ∀ w : ℂ, w.re ∈ Icc 0 J.modulus → 0 ≤ (Ψ w).re := fun w hw => by
      show 0 ≤ (conj (Φc (conj w))).re
      rw [Complex.conj_re]; exact hre' _ (by rw [Complex.conj_re]; exact hw)
    have hM2 : ∀ w : ℂ, w.re ∈ Icc 0 J.modulus → |(Ψ w).im - w.im| ≤ M := fun w hw => by
      have h3 := hM' (conj w) (by rw [Complex.conj_re]; exact hw)
      show |(conj (Φc (conj w))).im - w.im| ≤ M
      rw [Complex.conj_im] at h3 ⊢
      rw [← abs_neg]; convert h3 using 2; ring
    have hinj2 : InjOn Ψ {w | w.re ∈ Ioo 0 J.modulus} := fun w hw w' hw' e => by
      have h3 : Φc (conj w) = Φc (conj w') := (starRingEnd ℂ).injective e
      have h4 := hinj (show conj w ∈ {w : ℂ | w.re ∈ Ioo 0 J.modulus} by simpa using hw)
        (show conj w' ∈ {w : ℂ | w.re ∈ Ioo 0 J.modulus} by simpa using hw') h3
      exact (starRingEnd ℂ).injective h4
    have hpos2 : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → 0 < (Ψ w).re := fun w hw => by
      show 0 < (conj (Φc (conj w))).re
      rw [Complex.conj_re]; exact hpos _ (by rw [Complex.conj_re]; exact hw)
    have hsI2 : (fullTurn - I.force) - (-I.driver) ∈ Ioo 0 fullTurn :=
      ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
    have hsJ2 : (fullTurn - J.force) - (-J.driver) ∈ Ioo 0 fullTurn :=
      ⟨by linarith [hsJ.2], by linarith [hsJ.1]⟩
    have are2 : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ (b u).re := fun u hu => by
      show 0 ≤ (conj (a u)).re
      rw [Complex.conj_re]; exact are u hu
    have ainj2 : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, b u = b v → u = v := fun u hu v hv e =>
      ainj u hu v hv ((starRingEnd ℂ).injective e)
    have acont2 : ContinuousOn b (Icc 0 1) := Complex.continuous_conj.comp_continuousOn acont
    have a02 : b 0 = ((-I.driver : ℝ):ℂ)*Complex.I := by
      show conj (a 0) = _
      rw [a0, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    have ct2 : ∀ u ∈ Ioo (0:ℝ) 1, (b u).re = 0 →
        (b u).im ∈ Ioo (fullTurn - I.force) (-I.driver+fullTurn) ∨
          (b u).im ∈ Ioo (-I.driver-fullTurn) (fullTurn - I.force-fullTurn) := by
      intro u hu h0
      have h0' : (a u).re = 0 := by
        have : (conj (a u)).re = 0 := h0
        rwa [Complex.conj_re] at this
      have e : (b u).im = -(a u).im := Complex.conj_im _
      rw [e]
      rcases ct u hu h0' with g | g
      · exact Or.inr ⟨by linarith [g.2], by linarith [g.1]⟩
      · exact Or.inl ⟨by linarith [g.2], by linarith [g.1]⟩
    have val12 : ∀ y ∈ Icc (-J.driver) (fullTurn - J.force),
        Ψ ((y:ℂ)*Complex.I) ∈ {z : ℂ | z.re = 0 ∧ z.im ∈ Icc (-I.driver) (fullTurn - I.force)} ∨
          ∃ u ∈ Icc (0:ℝ) T, Ψ ((y:ℂ)*Complex.I) = b u := by
      intro y hy
      have e1 : Φc (((-y:ℝ):ℂ)*Complex.I) = Φc (((-y+fullTurn : ℝ):ℂ)*Complex.I) - (fullTurn:ℂ)*Complex.I := by
        rw [← per]; congr 3; ring
      rw [edge, e1]
      rcases val2 (-y+fullTurn) ⟨by linarith [hy.2], by linarith [hy.1]⟩ with ⟨t, ht, e⟩ | ⟨u, hu, e⟩
      · left
        rw [e]
        refine ⟨by simp, ?_, ?_⟩ <;> simp <;> linarith [ht.1, ht.2]
      · right
        exact ⟨u, hu, by rw [e, add_sub_cancel_right]⟩
    have hdrv2 : Ψ (((-J.driver : ℝ):ℂ)*Complex.I) = b T := by
      rw [edge, neg_neg, hdrv]
    have avoid2 : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → ∀ u ∈ Icc (0:ℝ) T, Ψ w ≠ b u := fun w hw u hu e =>
      avoid (conj w) (by rw [Complex.conj_re]; exact hw) u hu ((starRingEnd ℂ).injective e)
    have notconst2 : (∀ y ∈ Ioo (-J.driver) (fullTurn - J.force), Ψ ((y:ℂ)*Complex.I) = b T) → False := by
      intro h
      have hstub' := onstub T ⟨hTI.1.le, le_rfl⟩
      obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : I.logPoint (a T) = pole => hpole (h ▸ hstub'))
      refine not_const_edge hJ c (a := J.force - fullTurn) (b := J.driver) (by linarith [hsJ.2]) fun z hz => ?_
      have h3 := h (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [edge, neg_neg] at h3
      rw [← hcl.comm _ (hcs z), (starRingEnd ℂ).injective h3]
      exact hc.symm
    have w2 : Ψ (((fullTurn - J.force : ℝ):ℂ)*Complex.I) = conj w0 + (fullTurn:ℂ)*Complex.I := by
      rw [edge, show -(fullTurn - J.force) = J.force - fullTurn by ring, per, ← hw0, map_sub, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    have ew2 : Ψ (((fullTurn - J.force : ℝ):ℂ)*Complex.I) = ((fullTurn - tp : ℝ):ℂ)*Complex.I := by
      rw [w2, ew, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    have htpI2 : fullTurn - tp ∈ Ioo (fullTurn - I.force) (-I.driver+fullTurn) :=
      ⟨by linarith [htpI.2], by linarith [htpI.1]⟩
    have es2 : b s = Ψ (((fullTurn - J.force : ℝ):ℂ)*Complex.I) := by
      show conj (a s) = _
      rw [w2, es, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    obtain ⟨hsT, maxi⟩ := highest_contact (M := M) hm hc2 hre2 hM2 hinj2 hpos2 hsI2 hsJ2 hTI are2 ainj2 acont2 a02
      ct2 val12 hdrv2 avoid2 notconst2 ew2 htpI2 hs es2
    have hsT1 : s ∈ Icc (0:ℝ) 1 := hT1 s ⟨hs.1.le, hs.2⟩
    refine Or.inr ⟨tp, htpI, ew, ⟨s, ⟨hs.1, hsT⟩, ?_⟩, fun u hu y e => ?_⟩
    · rw [(hrun s hsT1).1, es, ew]; congr 1; push_cast; ring
    · have h3 := maxi u hu (-y) (by
        show conj (value (A.run u)) = _
        rw [e, value_pt', map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring)
      linarith

#print axioms forceImageB
end IGBlueprint.Root79Line2
