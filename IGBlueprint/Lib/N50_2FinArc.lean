import IGBlueprint.Lib.N57_2FinGlw

/-!
# Node 50.2: two arcs with ordered contacts do not separate

`two_arcs`: two simple curves with common ends, whose contacts have the same order on both, do not separate two points, if no pair of arcs
between two consecutive contacts separates them. By Janiszewski's theorem there would be a smallest contact up to which the points are separated;
near a contact the arcs are small and do not separate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- Two points off a third point are joined by a compact connected set off this point. -/
theorem join_off {x y z : Sph} (hx : x ≠ z) (hy : y ≠ z) : ∃ P : Set Sph, IsClosed P ∧ IsPreconnected P ∧ x ∈ P ∧ y ∈ P ∧ z ∉ P := by
  obtain ⟨M, hM⟩ : ∃ M : Sph ≃ₜ Sph, M z = pole := by
    induction z using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _, rfl⟩
    | coe w =>
      refine ⟨⟨⟨exchange ∘ translate (-w), translate w ∘ exchange, fun x => ?_, fun x => ?_⟩,
        N17_2Rev.continuous_exchange.comp (N5_2.continuous_translate _), (N5_2.continuous_translate _).comp N17_2Rev.continuous_exchange⟩, ?_⟩
      · show translate w (exchange (exchange (translate (-w) x))) = x
        have h := N49_2Fin.translate_neg w x
        rw [N3_2.exchange_exchange]
        have h := N49_2Fin.translate_neg (-w) x
        rwa [neg_neg] at h
      · show exchange (translate (-w) (translate w (exchange x))) = x
        rw [N49_2Fin.translate_neg w (exchange x), N3_2.exchange_exchange]
      · show exchange (pt (w + -w)) = pole
        rw [add_neg_cancel]; exact N59_2Fin.exchange_zero
  have key : ∀ {v : Sph}, v ≠ z → ∃ a : ℂ, M v = pt a := fun {v} hv => by
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 (show M v ≠ pole from fun e => hv (M.injective (e.trans hM.symm)))
    exact ⟨a, ha.symm⟩
  obtain ⟨a, ha⟩ := key hx
  obtain ⟨b, hb⟩ := key hy
  have hs : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image ℝ a b]; exact isCompact_Icc.image (by fun_prop)
  have hc : IsCompact (pt '' segment ℝ a b) := hs.image OnePoint.continuous_coe
  refine ⟨M.symm '' (pt '' segment ℝ a b), (hc.image M.symm.continuous).isClosed,
    (((convex_segment a b).isPreconnected).image _ OnePoint.continuous_coe.continuousOn).image _ M.symm.continuous.continuousOn,
    ⟨_, ⟨a, left_mem_segment ℝ a b, rfl⟩, by rw [← show M x = pt a from ha, M.symm_apply_apply]⟩,
    ⟨_, ⟨b, right_mem_segment ℝ a b, rfl⟩, by rw [← show M y = pt b from hb, M.symm_apply_apply]⟩, ?_⟩
  rintro ⟨_, ⟨c, -, rfl⟩, e⟩
  have h1 := congrArg M e
  rw [M.apply_symm_apply, hM] at h1
  exact OnePoint.coe_ne_infty c h1

theorem two_arcs {L R : Curve} (hL : L.Simple) (hR : R.Simple) (e0 : L.run 0 = R.run 0) (e1 : L.run 1 = R.run 1)
    (ord : ∀ a ∈ I, ∀ a' ∈ I, ∀ b ∈ I, ∀ b' ∈ I, L.run a = R.run a' → L.run b = R.run b' → a ≤ b → a' ≤ b')
    {x : Sph} (hx : x ∉ L.trace ∪ R.trace) (hs : north (-1) ∉ L.trace ∪ R.trace)
    (gap : ∀ p ∈ I, ∀ q ∈ I, ∀ p' ∈ I, ∀ q' ∈ I, p < q → L.run p = R.run p' → L.run q = R.run q' → (∀ r ∈ Ioo p q, L.run r ∉ R.trace) →
      ∃ D : Set Sph, x ∉ D ∧ north (-1) ∉ D ∧ IsPreconnected Dᶜ ∧ L.run '' Icc p q ⊆ D ∧ R.run '' Icc p' q' ⊆ D) :
    north (-1) ∈ connectedComponentIn (L.trace ∪ R.trace)ᶜ x := by
  have cL := N17_2Window.continuous_run L
  have cR := N17_2Window.continuous_run R
  set J : Set ℝ := {y ∈ I | L.run y ∈ R.trace} with hJ
  have hJc : IsClosed J := isClosed_Icc.inter ((N9_8.isClosed_trace R).preimage cL)
  have i0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have j0 : (0:ℝ) ∈ J := ⟨i0, e0 ▸ ⟨0, i0, rfl⟩⟩
  have j1 : (1:ℝ) ∈ J := ⟨i1, e1 ▸ ⟨1, i1, rfl⟩⟩
  have hg : ∀ y : ℝ, ∃ y', y ∈ J → y' ∈ I ∧ L.run y = R.run y' := fun y => by
    by_cases hy : y ∈ J
    · obtain ⟨y', h1, h2⟩ := hy.2; exact ⟨y', fun _ => ⟨h1, h2.symm⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose g hg using hg
  have gm : ∀ {p q}, p ∈ J → q ∈ J → p ≤ q → g p ≤ g q := fun hp hq h => ord _ hp.1 _ (hg _ hp).1 _ hq.1 _ (hg _ hq).1 (hg _ hp).2 (hg _ hq).2 h
  have gm' : ∀ {p q}, p ∈ J → q ∈ J → g p ≤ g q → p ≤ q := fun {p q} hp hq h => by
    rcases le_total p q with h1 | h1
    · exact h1
    · have h2 := le_antisymm h (gm hq hp h1)
      have := (hg _ hp).2
      rw [h2, ← (hg _ hq).2] at this
      exact (hL hp.1 hq.1 this).le
  have g0 : g 0 = 0 := hR (hg 0 j0).1 i0 (by rw [← (hg 0 j0).2, e0])
  have g1 : g 1 = 1 := hR (hg 1 j1).1 i1 (by rw [← (hg 1 j1).2, e1])
  let N : ℝ → ℝ → Set Sph := fun p q => L.run '' Icc p q ∪ R.run '' Icc (g p) (g q)
  have Ncl : ∀ p q, IsClosed (N p q) := fun p q => ((isCompact_Icc.image cL).isClosed).union (isCompact_Icc.image cR).isClosed
  have Nsub : ∀ {p q}, p ∈ J → q ∈ J → N p q ⊆ L.trace ∪ R.trace := fun hp hq =>
    union_subset_union (image_mono (Icc_subset_Icc hp.1.1 hq.1.2)) (image_mono (Icc_subset_Icc (hg _ hp).1.1 (hg _ hq).1.2))
  let ns : Set Sph → Prop := fun S => north (-1) ∈ connectedComponentIn Sᶜ x
  have nsm : ∀ {S S' : Set Sph}, S ⊆ S' → ns S' → ns S := fun h h' => connectedComponentIn_mono _ (compl_subset_compl.2 h) h'
  -- two consecutive pieces
  have ha : ∀ {p r q}, p ∈ J → r ∈ J → q ∈ J → p ≤ r → r ≤ q → ns (N p r) → ns (N r q) → ns (N p q) := fun {p r q} hp hr hq h1 h2 h3 h4 => by
    have e : N p q = N p r ∪ N r q := by
      show _ ∪ _ = (_ ∪ _) ∪ (_ ∪ _)
      rw [← Icc_union_Icc_eq_Icc h1 h2, ← Icc_union_Icc_eq_Icc (gm hp hr h1) (gm hr hq h2), image_union, image_union]
      ext w; simp only [mem_union]; tauto
    have hi : N p r ∩ N r q = {L.run r} := by
      have hrr := (hg _ hr).2
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨.inl ⟨r, ⟨h1, le_rfl⟩, rfl⟩, .inl ⟨r, ⟨le_rfl, h2⟩, rfl⟩⟩)
      rintro w ⟨⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, ⟨b, hb, e⟩ | ⟨b, hb, e⟩⟩
      · have haI : a ∈ I := ⟨hp.1.1.trans ha.1, ha.2.trans hr.1.2⟩
        have hbI : b ∈ I := ⟨hr.1.1.trans hb.1, hb.2.trans hq.1.2⟩
        have := hL hbI haI e
        rw [mem_singleton_iff, le_antisymm ha.2 (this ▸ hb.1)]
      · have haI : a ∈ I := ⟨hp.1.1.trans ha.1, ha.2.trans hr.1.2⟩
        have hbI : b ∈ I := ⟨(hg _ hr).1.1.trans hb.1, hb.2.trans (hg _ hq).1.2⟩
        have haJ : a ∈ J := ⟨haI, ⟨b, hbI, e⟩⟩
        have : b = g a := hR hbI (hg _ haJ).1 (e.trans (hg _ haJ).2)
        rw [mem_singleton_iff, le_antisymm ha.2 (gm' hr haJ (this ▸ hb.1))]
      · have haI : a ∈ I := ⟨(hg _ hp).1.1.trans ha.1, ha.2.trans (hg _ hr).1.2⟩
        have hbI : b ∈ I := ⟨hr.1.1.trans hb.1, hb.2.trans hq.1.2⟩
        have hbJ : b ∈ J := ⟨hbI, ⟨a, haI, e.symm⟩⟩
        have : a = g b := hR haI (hg _ hbJ).1 (e.symm.trans (hg _ hbJ).2)
        rw [mem_singleton_iff, ← e, le_antisymm (gm' hbJ hr (this ▸ ha.2)) hb.1]
      · have haI : a ∈ I := ⟨(hg _ hp).1.1.trans ha.1, ha.2.trans (hg _ hr).1.2⟩
        have hbI : b ∈ I := ⟨(hg _ hr).1.1.trans hb.1, hb.2.trans (hg _ hq).1.2⟩
        have := hR hbI haI e
        rw [mem_singleton_iff, hrr, le_antisymm ha.2 (this ▸ hb.1)]
    have hsub : N p r ∪ N r q ⊆ L.trace ∪ R.trace := e ▸ Nsub hp hq
    show _ ∈ connectedComponentIn (N p q)ᶜ x
    rw [e]
    exact N57_2Fin.jan_all (Ncl _ _) (Ncl _ _) (by rw [hi]; exact isPreconnected_singleton) (fun h => hs (hsub h)) (fun h => hx (hsub h))
      (fun h => hs (hsub h)) h3 h4
  -- near a contact
  have hb : ∀ r ∈ J, ∃ ε > 0, ∀ p ∈ J, ∀ q ∈ J, r - ε < p → q < r + ε → ns (N p q) := fun r hr => by
    have hrt : L.run r ∈ L.trace := ⟨r, hr.1, rfl⟩
    obtain ⟨P, P1, P2, P3, P4, P5⟩ := join_off (x := x) (y := north (-1)) (z := L.run r) (fun e => hx (.inl (e ▸ hrt))) (fun e => hs (.inl (e ▸ hrt)))
    obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (P1.isOpen_compl.preimage cL) r P5
    obtain ⟨η, hη, h2⟩ := Metric.isOpen_iff.1 (P1.isOpen_compl.preimage cR) (g r) (by show R.run (g r) ∉ P; rw [← (hg _ hr).2]; exact P5)
    -- the times on the second curve are continuous
    obtain ⟨δ', hδ', h3⟩ : ∃ δ' > 0, ∀ p ∈ J, |p - r| < δ' → |g p - g r| < η := by
      have hK : IsClosed (R.run '' (I ∩ {t | η ≤ |t - g r|})) :=
        ((isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).image cR).isClosed
      have hn : L.run r ∉ R.run '' (I ∩ {t | η ≤ |t - g r|}) := by
        rintro ⟨t, ⟨ht, ht'⟩, e⟩
        have := hR ht (hg _ hr).1 (e.trans (hg _ hr).2)
        rw [mem_ofPred_eq, this, sub_self, abs_zero] at ht'
        exact absurd hη (not_lt.2 ht')
      obtain ⟨δ', hδ', h4⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage cL) r hn
      refine ⟨δ', hδ', fun p hp hpr => not_le.1 fun h => h4 (show p ∈ ball r δ' from hpr) ⟨g p, ⟨(hg _ hp).1, h⟩, (hg _ hp).2.symm⟩⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun p hp q hq hp' hq' => ?_⟩
    have a1 := min_le_left δ δ'
    have a2 := min_le_right δ δ'
    have hd : Disjoint P (N p q) := by
      rw [disjoint_left]
      rintro w hw (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact h1 (show a ∈ ball r δ by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2]) hw
      · have hpq : p ≤ q := gm' hp hq (ha.1.trans ha.2)
        have b1 := abs_lt.1 (h3 p hp (by rw [abs_lt]; constructor <;> linarith))
        have b2 := abs_lt.1 (h3 q hq (by rw [abs_lt]; constructor <;> linarith))
        exact h2 (show a ∈ ball (g r) η by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2]) hw
    exact P2.subset_connectedComponentIn P3 (fun w hw => disjoint_left.1 hd hw) P4
  -- the first separating contact
  suffices h : ns (N 0 1) by
    have e : N 0 1 = L.trace ∪ R.trace := by show _ ∪ R.run '' Icc (g 0) (g 1) = _; rw [g0, g1]; rfl
    rw [← e]; exact h
  by_contra hcon
  set Q : Set ℝ := {q ∈ J | ¬ ns (N 0 q)} with hQ
  have hQb : BddBelow Q := ⟨0, fun q hq => hq.1.1.1⟩
  have hQn : Q.Nonempty := ⟨1, j1, hcon⟩
  set r := sInf Q with hr
  have hrJ : r ∈ J := hJc.closure_subset_iff.2 (fun q hq => hq.1) (csInf_mem_closure hQn hQb)
  obtain ⟨ε, hε, hloc⟩ := hb r hrJ
  obtain ⟨q₁, hq₁, hq₁'⟩ := exists_lt_of_csInf_lt hQn (show sInf Q < r + ε by linarith)
  have hrq : r ≤ q₁ := csInf_le hQb hq₁
  have hbefore : ∀ p ∈ J, p < r → ns (N 0 p) := fun p hp hpr => by
    by_contra h; exact absurd (csInf_le hQb ⟨hp, h⟩) (not_le.2 hpr)
  by_cases hnear : ∃ p ∈ J, r - ε < p ∧ p < r
  · obtain ⟨p, hp, h1, h2⟩ := hnear
    exact hq₁.2 (ha j0 hp hq₁.1 hp.1.1 (h2.le.trans hrq) (hbefore p hp h2) (hloc p hp q₁ hq₁.1 h1 hq₁'))
  push Not at hnear
  rcases hrJ.1.1.eq_or_lt with h0 | h0
  · exact hq₁.2 (hloc 0 j0 q₁ hq₁.1 (by linarith) hq₁')
  have h1 : 0 ≤ r - ε := not_lt.1 fun h => absurd h0 (not_lt.2 (hnear 0 j0 h))
  set S := J ∩ Icc 0 (r - ε) with hS
  have hSn : S.Nonempty := ⟨0, j0, le_rfl, h1⟩
  have hSb : BddAbove S := ⟨r - ε, fun q hq => hq.2.2⟩
  have hp : sSup S ∈ S := (hJc.inter isClosed_Icc).csSup_mem hSn hSb
  set p := sSup S with hpd
  have hpr : p < r := by linarith [hp.2.2]
  have hfree : ∀ t ∈ Ioo p r, L.run t ∉ R.trace := fun t ht h => by
    have htJ : t ∈ J := ⟨⟨hp.1.1.1.trans ht.1.le, ht.2.le.trans hrJ.1.2⟩, h⟩
    rcases le_or_gt t (r - ε) with h2 | h2
    · exact absurd (le_csSup hSb ⟨htJ, htJ.1.1, h2⟩) (not_le.2 ht.1)
    · exact absurd ht.2 (not_lt.2 (hnear t htJ h2))
  obtain ⟨D, d1, d2, d3, d4, d5⟩ := gap p hp.1.1 r hrJ.1 _ (hg _ hp.1).1 _ (hg _ hrJ).1 hpr (hg _ hp.1).2 (hg _ hrJ).2 hfree
  have h3 : ns (N p r) := nsm (union_subset d4 d5) (d3.subset_connectedComponentIn (show x ∈ Dᶜ from d1) Subset.rfl d2)
  have h4 : ns (N 0 r) := ha j0 hp.1 hrJ hp.1.1.1 hpr.le (hbefore p hp.1 hpr) h3
  exact hq₁.2 (ha j0 hrJ hq₁.1 h0.le hrq h4 (hloc r hrJ q₁ hq₁.1 (by linarith) hq₁'))

end IGBlueprint.Lib.N50_2Fin
