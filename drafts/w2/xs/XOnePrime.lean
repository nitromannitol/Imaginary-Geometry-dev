import XSideRoot
import XPinch
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# `XOnePrime`, and with it `XSide` for a finite line 1

`loop_sides`: a loop through `a` whose two ends lie on one side of a line cannot separate two points which touch the other
side and are joined by a set that misses that first side and meets the loop only at `a` (Janiszewski).  With the pinch lemma
this gives `xOnePrime`.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79XCover

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge IGBlueprint.Lib.N29_1
open scoped Real Classical

theorem loop_sides {u : ℝ → ℂ} {a x q : ℂ} {V W S : Set ℂ} {b : ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hi : InjOn u (Ico 0 1)) (u0 : u 0 = a) (u1 : u 1 = a) (Vc : IsPreconnected V) (Wo : IsOpen W)
    (Wc : IsPreconnected W) (VW : Disjoint V W) (aV : a ∉ V) (b0 : 0 < b)
    (start : ∀ t ∈ Ioo (0 : ℝ) 1, t < b → u t ∈ W) (fin : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - b < t → u t ∈ W)
    (xV : x ∈ closure V) (qV : q ∈ closure V) (xW : x ∉ W) (qW : q ∉ W) (xa : x ≠ a) (qa : q ≠ a)
    (Sc : IsPreconnected S) (xS : x ∈ S) (qS : q ∈ S) (SW : Disjoint S W) (Sa : S ∩ u '' Icc 0 1 ⊆ {a})
    (qu : q ∉ u '' Icc 0 1) : q ∈ connectedComponentIn (u '' Icc 0 1)ᶜ x := by
  obtain ⟨t0, t00, t0b, t04⟩ : ∃ t0 : ℝ, 0 < t0 ∧ t0 < b ∧ t0 ≤ 1 / 4 :=
    ⟨min (b / 2) (1 / 4), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  have e0 : t0 ∈ Ioo (0 : ℝ) 1 := ⟨t00, by linarith⟩
  have e1 : 1 - t0 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have pW : u t0 ∈ W := start _ e0 t0b
  have pW' : u (1 - t0) ∈ W := fin _ e1 (by linarith)
  have Wpc : IsPathConnected W := Wo.isConnected_iff_isPathConnected.1 ⟨⟨_, pW⟩, Wc⟩
  have J : JoinedIn W (u t0) (u (1 - t0)) := Wpc.joinedIn _ pW _ pW'
  set γ : Path (u t0) (u (1 - t0)) := J.somePath with hγ
  set P : Set ℂ := range γ with hP
  have PW : P ⊆ W := by rintro _ ⟨s, rfl⟩; exact J.somePath_mem s
  have Pc : IsPreconnected P := isPreconnected_range γ.continuous
  have Pk : IsCompact P := isCompact_range γ.continuous
  set E : Set ℝ := Icc 0 t0 ∪ Icc (1 - t0) 1 with hE
  set M : Set ℝ := Icc t0 (1 - t0) with hM
  have E01 : E ⊆ Icc 0 1 := union_subset (Icc_subset_Icc le_rfl e0.2.le) (Icc_subset_Icc e1.1.le le_rfl)
  have M01 : M ⊆ Icc 0 1 := Icc_subset_Icc e0.1.le e1.2.le
  set A : Set ℂ := u '' E ∪ P with hA
  set B : Set ℂ := u '' M ∪ P with hB
  have Ak : IsCompact A := ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hu.mono E01)).union Pk
  have Bk : IsCompact B := (isCompact_Icc.image_of_continuousOn (hu.mono M01)).union Pk
  have ua : ∀ t ∈ Ico (0 : ℝ) 1, u t = a → t = 0 := fun t ht h =>
    hi ht ⟨le_rfl, one_pos⟩ (h.trans u0.symm)
  have AB : A ∩ B = P := by
    refine Subset.antisymm ?_ fun z hz => ⟨Or.inr hz, Or.inr hz⟩
    rintro z ⟨h | h, h'⟩
    swap
    · exact h
    rcases h' with ⟨t, ht, rfl⟩ | h'
    swap
    · exact h'
    obtain ⟨s, hs, es⟩ := h
    have tI : t ∈ Ico (0 : ℝ) 1 := ⟨t00.le.trans ht.1, ht.2.trans_lt e1.2⟩
    have t0' : t ≠ 0 := (t00.trans_le ht.1).ne'
    have s0 : s ≠ 0 := fun h => t0' (ua t tI (by rw [← es, h, u0]))
    have s1 : s ≠ 1 := fun h => t0' (ua t tI (by rw [← es, h, u1]))
    have sI : s ∈ Ico (0 : ℝ) 1 := ⟨(E01 hs).1, lt_of_le_of_ne (E01 hs).2 s1⟩
    have st : s = t := hi sI tI es
    subst st
    have : s = t0 ∨ s = 1 - t0 := by
      rcases hs with hs | hs
      · exact Or.inl (le_antisymm hs.2 ht.1)
      · exact Or.inr (le_antisymm ht.2 hs.1)
    rcases this with h | h
    · rw [h]; exact ⟨0, γ.source⟩
    · rw [h]; exact ⟨1, γ.target⟩
  have AW : A ⊆ W ∪ {a} := by
    rintro z (⟨s, hs, rfl⟩ | h)
    swap
    · exact Or.inl (PW h)
    by_cases s0 : s = 0
    · exact Or.inr (by rw [s0, u0]; rfl)
    by_cases s1 : s = 1
    · exact Or.inr (by rw [s1, u1]; rfl)
    have sI : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (E01 hs).1 (Ne.symm s0), lt_of_le_of_ne (E01 hs).2 s1⟩
    rcases hs with hs | hs
    · exact Or.inl (start s sI (hs.2.trans_lt t0b))
    · exact Or.inl (fin s sI (lt_of_lt_of_le (by linarith) hs.1))
  have aM : a ∉ u '' M := by
    rintro ⟨t, ht, h⟩
    have := ua t ⟨t00.le.trans ht.1, ht.2.trans_lt e1.2⟩ h
    exact (t00.trans_le ht.1).ne' this
  have VA : V ⊆ Aᶜ := fun z hz h => by
    rcases AW h with h | h
    · exact disjoint_left.1 VW hz h
    · exact aV (mem_singleton_iff.1 h ▸ hz)
  have SB : S ⊆ Bᶜ := by
    rintro z hz (h | h)
    · have : z = a := Sa ⟨hz, image_mono M01 h⟩
      exact aM (this ▸ h)
    · exact disjoint_left.1 SW hz (PW h)
  have xA : x ∉ A := fun h => by
    rcases AW h with h | h
    exacts [xW h, xa h]
  have qA : q ∉ A := fun h => by
    rcases AW h with h | h
    exacts [qW h, qa h]
  have xAB : x ∉ A ∪ B := by
    rintro (h | h)
    exacts [xA h, SB xS h]
  have qAB : q ∉ A ∪ B := by
    rintro (h | h)
    exacts [qA h, SB qS h]
  have cA : q ∈ connectedComponentIn Aᶜ x := by
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 Ak.isClosed.isOpen_compl x xA
    obtain ⟨s, s0, hs⟩ := Metric.isOpen_iff.1 Ak.isClosed.isOpen_compl q qA
    obtain ⟨v, hv, dv⟩ := Metric.mem_closure_iff.1 xV r r0
    obtain ⟨w, hw, dw⟩ := Metric.mem_closure_iff.1 qV s s0
    have c1 : IsPreconnected (ball x r ∪ V) :=
      (convex_ball x r).isPreconnected.union v (mem_ball'.2 dv) hv Vc
    have c2 : IsPreconnected (ball x r ∪ V ∪ ball q s) :=
      c1.union w (Or.inr hw) (mem_ball'.2 dw) (convex_ball q s).isPreconnected
    exact c2.subset_connectedComponentIn (Or.inl (Or.inl (mem_ball_self r0)))
      (union_subset (union_subset hr VA) hs) (Or.inr (mem_ball_self s0))
  have cB : q ∈ connectedComponentIn Bᶜ x := Sc.subset_connectedComponentIn xS SB qS
  have c := QuantumZipper.CA.Topo.janiszewski Ak Bk (AB ▸ Pc) xAB qAB cA cB
  refine connectedComponentIn_mono x (compl_subset_compl.2 ?_) c
  rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt t t0 with h | h
  · exact Or.inl (Or.inl ⟨t, Or.inl ⟨ht.1, h⟩, rfl⟩)
  rcases le_or_gt (1 - t0) t with h' | h'
  · exact Or.inl (Or.inl ⟨t, Or.inr ⟨h', ht.2⟩, rfl⟩)
  · exact Or.inr (Or.inl ⟨t, ⟨h.le, h'.le⟩, rfl⟩)

theorem xOnePrime : XOnePrime := by
  intro I J A B T Φ Φc g hc hB G ho hf y y' _ _ e n u hu h hsides
  have hI := g.markI
  have hJ := g.markJ
  have hr := g.reads
  have R := read_facts I J Φ hI hJ g.outer hr.1 hr.2.1
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  obtain ⟨αc, αi, -, h0, hre, -, -, htr, -, -⟩ := line_facts I J A T hI g.line g.time g.stub
  set α : ℝ → ℂ := fun u => value ((A.part 0 T).run u) with hα
  have mI : 0 < I.modulus := R.posI
  have mJ : 0 < J.modulus := R.posJ
  have zre : ∀ y : ℝ, ((y : ℂ) * Complex.I).re = 0 := fun y => by simp
  have zmem : ∀ y : ℝ, (y : ℂ) * Complex.I ∈ closedStrip J.modulus := fun y =>
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 J.modulus by rw [zre]; exact ⟨le_rfl, mJ.le⟩
  have sub : strip J.modulus ⊆ closedStrip J.modulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have lim : ∀ y : ℝ, Tendsto Φ (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)) (𝓝 (Φc (y * Complex.I))) := by
    intro y
    exact ((hc.cont _ (zmem y)).mono_left (nhdsWithin_mono _ sub)).congr'
      (eventually_mem_nhdsWithin.mono fun z hz => hc.eq hz)
  have logv : ∀ y : ℝ, J.logPoint (y * Complex.I) ∈ J.stub.trace := fun y => sJ.edge _ (zre y)
  have notimg : ∀ y : ℝ, Φc (y * Complex.I) ∉ Φ '' strip J.modulus := by
    rintro y ⟨w, hw, e⟩
    have e2 : J.logPoint w = J.logPoint (y * Complex.I) := by
      rw [← (hr.2.1 w hw).2, e, hc.comm _ (zmem y)]
    have hmem := sJ.mem w hw
    exact hmem.2 fun h3 => connectedComponentIn_subset _ _ h3 (e2 ▸ logv y)
  have onbd : ∀ y : ℝ, (Φc (y * Complex.I)).re = 0 ∨
      ∃ u ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, Φc (y * Complex.I) = α u + n * τ := by
    intro y
    set z := Φc (y * Complex.I) with hz
    have zc := hc.maps _ (zmem y)
    rw [← hz] at zc
    have zm : z.re ≠ I.modulus := fun e => by
      have := (hc.edge _ (zmem y)).2 (by rw [← hz]; exact e)
      rw [zre] at this
      exact mJ.ne this
    have zlt : z.re < I.modulus := lt_of_le_of_ne zc.2 zm
    rcases zc.1.lt_or_eq with hpos | hzero
    swap
    · exact Or.inl hzero.symm
    have hzJ : I.logPoint z ∈ J.stub.trace := by rw [hz, hc.comm _ (zmem y)]; exact logv y
    have hznI : I.logPoint z ∉ I.stub.trace := fun h'' =>
      (sI.mem z ⟨hpos, zlt⟩).2 fun h3 => connectedComponentIn_subset _ _ h3 h''
    rw [htr] at hzJ
    rcases hzJ with h'' | ⟨u, hu, e2⟩
    · exact absurd h'' hznI
    have e3 : I.logPoint (α u) = I.logPoint z := e2
    rcases (hre u hu).1.lt_or_eq with hp | h00
    · obtain ⟨n, hn⟩ := (sI.inj (α u) ⟨hp, (hre u hu).2⟩ z ⟨hpos, zlt⟩).1 (congrArg value e3)
      exact Or.inr ⟨u, hu, n, hn⟩
    · exact absurd (e3 ▸ sI.edge _ h00.symm) hznI
  have off : ∀ (n : ℤ), ∀ v ∈ Icc (0 : ℝ) 1, α v + n * τ ∉ Φ '' strip J.modulus := by
    rintro n v hv ⟨w, hw, e⟩
    have hzw : J.logPoint w = I.logPoint (α v) := by
      rw [← (hr.2.1 w hw).2, e, sI.per]
    have hmem := sJ.mem w hw
    refine hmem.2 fun h3 => connectedComponentIn_subset _ _ h3 ?_
    rw [hzw, htr]
    exact Or.inr ⟨v, hv, rfl⟩
  -- line 1
  have hb := ho.1 false
  simp only [Bool.false_eq_true, if_false] at hb
  obtain ⟨bsimple, bstart, bfinish, btrace, -⟩ := hb
  have pa : ProperLine (I.extendedLine B).pos := properLine_ext hI bsimple bstart bfinish btrace hf
  obtain ⟨t, ht, htA⟩ := hB
  have Tmem : T ∈ Icc (0 : ℝ) 1 := ⟨g.time.1.le, g.time.2.le⟩
  set σ : ℝ := t * T with hσ
  have σI : ∀ v ∈ Icc (0 : ℝ) 1, σ * v ∈ Icc (0 : ℝ) 1 := fun v hv =>
    unitInterval.mul_mem (unitInterval.mul_mem ht Tmem) hv
  have prun : ∀ v ∈ Icc (0 : ℝ) 1, (A.part 0 T).run v = B.run (σ * v) := by
    intro v hv
    have Tv : T * v ∈ Icc (0 : ℝ) 1 := unitInterval.mul_mem Tmem hv
    rw [IGBlueprint.Lib.N48_3Fin.part_run A Tmem hv, ← htA, IGBlueprint.Lib.N48_3Fin.part_run B ht Tv, hσ, mul_assoc]
  have σ0 : 0 < σ := by
    refine lt_of_le_of_ne (mul_nonneg ht.1 Tmem.1) fun h => ?_
    have e1 : (A.part 0 T).run 1 = (A.part 0 T).run 0 := by
      rw [prun 1 (right_mem_Icc.2 zero_le_one), prun 0 (left_mem_Icc.2 zero_le_one), ← h]; simp
    have := αi (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) (congrArg value e1)
    exact one_ne_zero this
  have online : ∀ (k : ℤ), ∀ v ∈ Icc (0 : ℝ) 1, ((I.extendedLine B).translate k).pos (σ * v) = α v + k * τ := by
    intro k v hv
    have s := σI v hv
    have f1 : (I.extendedLine B).pos (σ * v) = value (B.run (σ * v)) := by
      show (if σ * v < 0 then value B.start + (σ * v : ℝ) else if σ * v ≤ 1 then value (B.run (σ * v))
        else value B.finish + (σ * v - 1 : ℝ)) = _
      rw [if_neg (not_lt.2 s.1), if_pos s.2]
    show deck k ((I.extendedLine B).pos (σ * v)) = α v + k * τ
    rw [f1, ← prun v hv]
    simp only [deck]
    simp [τ, fullTurn, hα]
    ring
  have vs : (value B.start).re = 0 := by
    rw [bstart]
    show (((I.driver : ℝ) : ℂ) * Complex.I).re = 0
    simp
  have left_of : ∀ (k : ℤ) (s : ℝ), s < 0 → (((I.extendedLine B).translate k).pos s).re < 0 := by
    intro k s hs
    have f1 : (I.extendedLine B).pos s = value B.start + s := by
      show (if s < 0 then value B.start + s else if s ≤ 1 then value (B.run s)
        else value B.finish + (s - 1 : ℝ)) = _
      rw [if_pos hs]
    show (deck k ((I.extendedLine B).pos s)).re < 0
    have : deck k ((I.extendedLine B).pos s) = (I.extendedLine B).pos s + k * τ := by
      simp only [deck]
      simp [τ, fullTurn]
      ring
    rw [this, add_int_re, f1, add_re, vs, ofReal_re, zero_add]
    exact hs
  -- two heights
  have core : ∀ y y' : ℝ, y < y' → Φc (y * Complex.I) = Φc (y' * Complex.I) →
      value ((A.part 0 T).run u) + n * τ = Φc (y * Complex.I) →
      (∀ m : ℤ, ∀ v ∈ Ico (0 : ℝ) 1, value ((A.part 0 T).run v) + m * τ = Φc (y * Complex.I) →
        (m ≤ 0 → NearIn J Φ y ((I.extendedLine B).translate m).above ∧
            NearIn J Φ y' ((I.extendedLine B).translate m).above) ∧
        (1 ≤ m → NearIn J Φ y ((I.extendedLine B).translate m).below ∧
            NearIn J Φ y' ((I.extendedLine B).translate m).below)) → False := by
    intro y y' hlt e h hsides
    set a := Φc (y * Complex.I) with ha
    obtain ⟨U, Uo, Ub, haU, hS, ⟨s, -, hsU⟩, -, w, wc, wi, w0, w1, wΦ, wS⟩ :=
      pinch_loop R hlt (φ := fun s => Φc (s * Complex.I)) (a := a) (fun s _ => lim s) (fun s _ => notimg s) rfl e.symm
    set q := Φc (s * Complex.I) with hq
    have are : 0 ≤ a.re := (hc.maps _ (zmem y)).1
    -- the inside of the loop is to the right of the imaginary axis
    set L : Set ℂ := {w | w.re < 0} with hL
    have Lc : IsPreconnected L := ((convex_Iio (0 : ℝ)).linear_preimage reLm).isPreconnected
    have left : ∀ z : ℂ, z.re ≤ 0 → z ∉ U := by
      intro z hz zU
      obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 Uo z zU
      have m : z - ((r / 2 : ℝ) : ℂ) ∈ U := hr (by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith)
      have mL : z - ((r / 2 : ℝ) : ℂ) ∈ L := by
        show (z - ((r / 2 : ℝ) : ℂ)).re < 0
        rw [sub_re, ofReal_re]; linarith
      have dis : Disjoint L (Φ '' strip J.modulus) := by
        refine disjoint_left.2 ?_
        rintro z hz ⟨w, hw, rfl⟩
        exact lt_asymm (R.maps hw).1 hz
      have sub := hS L Lc (fun h' => absurd h' (not_lt.2 are)) dis ⟨_, mL, m⟩
      obtain ⟨M, hM⟩ := (Ub.subset sub).exists_norm_le
      have h1 := hM _ (show ((-(|M| + 1) : ℝ) : ℂ).re < 0 by rw [ofReal_re]; linarith [abs_nonneg M])
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at h1
      linarith [le_abs_self M]
    rcases onbd s with h00 | ⟨v, hv, k, hn⟩
    · exact left q h00.le hsU
    rw [← hq] at hn
    have pk : ProperLine ((I.extendedLine B).translate k).pos := IGBlueprint.Lib.N29_2.properLine_deck pa k
    set f : ℝ → ℂ := ((I.extendedLine B).translate k).pos with hf'
    set S : Set ℂ := f '' Icc (-1) (σ * v) with hSd
    have Sc : IsPreconnected S := isPreconnected_Icc.image _ pk.cont.continuousOn
    have mid : ∀ s ∈ Icc (-1 : ℝ) (σ * v), 0 ≤ s → s / σ ∈ Icc 0 v ∧ f s = α (s / σ) + k * τ := by
      intro s hs s0
      have le : s / σ ≤ v := (div_le_iff₀ σ0).2 (by rw [mul_comm]; exact hs.2)
      have m : s / σ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg s0 σ0.le, le.trans hv.2⟩
      refine ⟨⟨m.1, le⟩, ?_⟩
      rw [← online k _ m, mul_div_cancel₀ _ σ0.ne']
    have Sdis : Disjoint S (Φ '' strip J.modulus) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ him
      rcases lt_or_ge s 0 with s0 | s0
      · obtain ⟨w', hw', e'⟩ := him
        have h1 := (R.maps hw').1
        rw [e'] at h1
        exact lt_asymm h1 (left_of k s s0)
      · obtain ⟨m, fe⟩ := mid s hs s0
        rw [fe] at him
        exact off k _ ⟨m.1, m.2.trans hv.2⟩ him
    have σv : 0 ≤ σ * v := mul_nonneg σ0.le hv.1
    have qS : q ∈ S := ⟨σ * v, ⟨by linarith, le_rfl⟩, (online k v hv).trans hn.symm⟩
    set x : ℂ := f (-1) with hx
    have xre : x.re < 0 := left_of k (-1) (by norm_num)
    have xS : x ∈ S := ⟨-1, ⟨le_rfl, by linarith⟩, rfl⟩
    have aS : a ∈ S := by
      by_contra aS
      exact left _ xre.le (hS S Sc aS Sdis ⟨q, qS, hsU⟩ xS)
    obtain ⟨s', hs', es'⟩ := aS
    have s'0 : 0 ≤ s' := by
      by_contra c
      have := left_of k s' (not_le.1 c)
      rw [← hf', es'] at this
      exact absurd are (not_le.2 this)
    obtain ⟨m', fe'⟩ := mid s' hs' s'0
    set v' : ℝ := s' / σ with hv'd
    have ev : α v' + k * τ = a := by rw [← fe', es']
    have v'v : v' < v := lt_of_le_of_ne m'.2 fun c => haU (by rw [← ev, c, ← hn]; exact hsU)
    have v'I : v' ∈ Ico (0 : ℝ) 1 := ⟨m'.1, v'v.trans_le hv.2⟩
    have side := hsides k v' v'I ev
    have qa : q ≠ a := fun c => haU (c ▸ hsU)
    have inimg : ∀ t ∈ Icc (0 : ℝ) 1, w t = a ∨ w t ∈ Φ '' strip J.modulus := by
      intro t ht
      by_cases h0' : t = 0
      · exact Or.inl (h0' ▸ w0)
      by_cases h1' : t = 1
      · exact Or.inl (h1' ▸ w1)
      have tI : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0'), lt_of_le_of_ne ht.2 h1'⟩
      exact Or.inr ⟨_, (wΦ t tI).1, (wΦ t tI).2.symm⟩
    have SΓ : S ∩ w '' Icc 0 1 ⊆ {a} := by
      rintro z ⟨hz, t, ht, rfl⟩
      rcases inimg t ht with h' | h'
      · exact h'
      · exact absurd h' (disjoint_left.1 Sdis hz)
    have qΓ : q ∉ w '' Icc 0 1 := by
      rintro ⟨t, ht, h'⟩
      rcases inimg t ht with c' | c'
      · exact qa (h'.symm.trans c')
      · rw [h'] at c'
        exact notimg s c'
    have xa : x ≠ a := fun c => absurd are (not_le.2 (c ▸ xre))
    have xΓ : x ∉ w '' Icc 0 1 := fun c => xa (SΓ ⟨xS, c⟩)
    -- the ends of the loop
    set c : ℝ → ℂ := fun t => ⟨J.modulus / 2 * Real.sin (π * t), y + t * (y' - y)⟩ with hcd
    have cc : Continuous c := by
      have e : c = fun t => ((J.modulus / 2 * Real.sin (π * t) : ℝ) : ℂ) + ((y + t * (y' - y) : ℝ) : ℂ) * Complex.I := by
        funext t
        exact Complex.mk_eq_add_mul_I _ _
      rw [e]
      fun_prop
    have near : ∀ (t0 yv : ℝ) (W : Set ℂ), c t0 = yv * Complex.I → NearIn J Φ yv W →
        ∃ b > 0, ∀ t ∈ Ioo (0 : ℝ) 1, |t - t0| < b → w t ∈ W := by
      intro t0 yv W c0 hn
      have tc : Tendsto c (𝓝[Ioo 0 1] t0) (𝓝[J.openStrip] ((yv : ℂ) * Complex.I)) := by
        rw [← c0]
        exact tendsto_nhdsWithin_iff.2 ⟨(cc.tendsto t0).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t ht => (wΦ t ht).1⟩
      obtain ⟨b, b0, hb⟩ := Metric.mem_nhdsWithin_iff.1 (tc.eventually hn)
      refine ⟨b, b0, fun t ht d => ?_⟩
      rw [(wΦ t ht).2]
      exact hb ⟨by rwa [mem_ball, Real.dist_eq], ht⟩
    have c0 : c 0 = y * Complex.I := by
      apply Complex.ext <;> simp [hcd]
    have c1 : c 1 = y' * Complex.I := by
      apply Complex.ext <;> simp [hcd]
    obtain ⟨pU, pD, pdisj, pcov, cU, cD, -, -⟩ := pk.sides
    have both := pk.subset_closure_sides
    have Sline : S ⊆ range f := image_subset_range _ _
    -- the contradiction, `W` the side of the two ends and `V` the other side
    have fin : ∀ V W : Set ℂ, IsPreconnected V → IsOpen W → IsPreconnected W → Disjoint V W →
        Disjoint (range f) V → Disjoint (range f) W → range f ⊆ closure V →
        NearIn J Φ y W → NearIn J Φ y' W → False := by
      intro V W Vc Wo Wc VW rV rW rcl n0 n1
      obtain ⟨b, b0, hb⟩ := near 0 y W c0 n0
      obtain ⟨b', b0', hb'⟩ := near 1 y' W c1 n1
      have aline : a ∈ range f := Sline ⟨s', hs', es'⟩
      have con := loop_sides (u := w) (a := a) (x := x) (q := q) (V := V) (W := W) (S := S) (b := min b b') wc wi w0 w1
        Vc Wo Wc VW (disjoint_left.1 rV aline) (lt_min b0 b0')
        (fun t ht d => hb t ht (by rw [sub_zero, abs_of_pos ht.1]; exact d.trans_le (min_le_left _ _)))
        (fun t ht d => hb' t ht (by
          rw [abs_sub_comm, abs_of_pos (sub_pos.2 ht.2)]
          have := min_le_right b b'
          linarith))
        (rcl (Sline xS)) (rcl (Sline qS)) (disjoint_left.1 rW (Sline xS)) (disjoint_left.1 rW (Sline qS)) xa qa
        Sc xS qS (disjoint_of_subset_left Sline rW) SΓ qΓ
      have sub := wS (connectedComponentIn (w '' Icc 0 1)ᶜ x) isPreconnected_connectedComponentIn
        (disjoint_left.2 fun z hz => connectedComponentIn_subset (w '' Icc 0 1)ᶜ x hz) ⟨q, con, hsU⟩
      exact left _ xre.le (sub (mem_connectedComponentIn xΓ))
    by_cases k0 : k ≤ 0
    · obtain ⟨n0, n1⟩ := side.1 k0
      exact fin _ _ cD pU cU pdisj.symm (disjoint_left.2 fun z hz h => (pcov ▸ Or.inr h : z ∈ (range _)ᶜ) hz)
        (disjoint_left.2 fun z hz h => (pcov ▸ Or.inl h : z ∈ (range _)ᶜ) hz)
        (both.trans inter_subset_right) n0 n1
    · obtain ⟨n0, n1⟩ := side.2 (by omega)
      exact fin _ _ cU pD cD pdisj (disjoint_left.2 fun z hz h => (pcov ▸ Or.inl h : z ∈ (range _)ᶜ) hz)
        (disjoint_left.2 fun z hz h => (pcov ▸ Or.inr h : z ∈ (range _)ᶜ) hz)
        (both.trans inter_subset_left) n0 n1
  rcases lt_trichotomy y y' with hlt | heq | hlt
  · exact (core y y' hlt e h hsides).elim
  · exact heq
  · refine (core y' y hlt e.symm (h.trans e) fun m v hv hm => ?_).elim
    have := hsides m v hv (hm.trans e.symm)
    exact ⟨fun k => ⟨(this.1 k).2, (this.1 k).1⟩, fun k => ⟨(this.2 k).2, (this.2 k).1⟩⟩

/-- `XSide` for a finite line 1. -/
theorem xsideFin : XSideFin := xsideFin_of xsides xOnePrime

/-- **`ForceOnPiece`.** -/
theorem forceOnPiece : ForceOnPiece := forceOnPiece_of_onePrime xOnePrime

#print axioms IGBlueprint.Root79XCover.xOnePrime
#print axioms IGBlueprint.Root79XCover.xsideFin
#print axioms IGBlueprint.Root79XCover.forceOnPiece

end IGBlueprint.Root79XCover
