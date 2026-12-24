import IGBlueprint.Lib.N29_11FinTrans
import IGBlueprint.Lib.N29_11FinContact
import IGBlueprint.Lib.N27_5Transfer
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N29_8PropPairs
import IGBlueprint.Lib.N30_2AroundBase

/-!
# IG IV 1.7-1.9, piece K5 (a): the rule and the matching at every common point of two rays

For two interior rays of one field of a proper connected domain, the half plane among them: at
every common point, also at repeated visits and at limits of contacts, either the two incoming
stretches agree, and then both pairs of traversals are matched, or they do not, and then the
signed rule of `Passage.rule` holds. This is the form of `LocalRule` (27.5), there at fresh common
points only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- The rule and the matching at the common point `a.pos s = b.pos t`, with `a` the receiver:
if `b` has come along `a`, the two arrive and leave together; if not, `Passage.rule` holds; and
`a` never leaves along the stretch on which `b` has come. -/
def MeetRule (k : ℝ) (a b : Passage) (s t : ℝ) : Prop :=
  (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
  (¬ a.sameIn b s t → a.rule b k s t) ∧
  ¬ ∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ v < t ∧ a.piece s u = b.piece t v

namespace K5

open IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin

theorem meetRule_of_local {T : GatePair → Set HField} {O : Window} {H : Fld O} {a b : Passage} {k s t : ℝ}
    (h : LocalRule k T H a b s t) : MeetRule k a b s t :=
  ⟨h.1, fun hs => (h.2.1 hs).2, h.2.2.2⟩

/-- A plane ray sample at the seed `z`, on the branch of the ray `ray F θ z h` up to a deck turn. -/
def Aligned (k : ℝ) (F : WPField (sd k).r → PlaneRay) (θ : ℝ) (z : ℂ) (S : PlaneField → Ray) : Prop :=
  RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id S ∧
    ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F θ z h).addIndex j).sequence

/-- The passage of a sample. -/
def pas (k θ : ℝ) (z : ℂ) (S : PlaneField → Ray) (h : PlaneField) : Passage :=
  Passage.fromRay ⊤ z (S h) (sd k) θ 0

variable {k θ φ : ℝ} {z w : ℂ} {F : WPField (sd k).r → PlaneRay} {h : PlaneField} {S : PlaneField → Ray}

theorem pas_facts {j : ℤ} (hn : Nice (ray F θ z h)) (e : S h = ((ray F θ z h).addIndex j).sequence) :
    (pas k θ z S h).I = univ ∧ (pas k θ z S h).pos = ln F θ z h ∧ IsPath (pas k θ z S h) ∧
      (∀ s, (pas k θ z S h).fresh s ↔ Fr (ln F θ z h) s) ∧
      ∀ s₀ s : ℝ, s₀ < s → ∃ r u, s₀ < r ∧ u < s ∧ (pas k θ z S h).freshInterval r u := by
  unfold pas
  rw [e]
  refine ⟨hn.dom, funext fun t => hn.pos_eq t, hn.isPath, fun s => hn.fresh_iff, fun s₀ s h0 => ?_⟩
  obtain ⟨r, u, h1, -, h3, h4⟩ := (hn.fine j z).exists_fresh (p := sd k) (θ := θ) (j := 0) (s₀ := s₀)
    (s := s) (by rw [hn.alive]; trivial) h0
  exact ⟨r, u, h1, h3, h4⟩

theorem argOf_turn {x : ℝ} {v : ℂ} (h : ArgOf x v) (n : ℤ) : ArgOf (x + n * (2 * π)) v := by
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add, show (n : ℂ) * (2 * (π : ℂ)) * Complex.I = n * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem argOf_sub {x y : ℝ} {v : ℂ} (h : ArgOf x v) (h' : ArgOf y v) : ∃ n : ℤ, x = y + n * (2 * π) := by
  have h0 : (‖v‖ : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]; exact h.1
  have e : cis x = cis y := mul_left_cancel₀ h0 (h.2.symm.trans h'.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  refine ⟨n, ?_⟩
  have h1 := congrArg Complex.im hn
  simpa using h1

/-- Two lifts of the secants of one arc differ by a whole number of turns, the same for all pairs. -/
theorem secants_turn {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f (secantDomain J)) (hg : ContinuousOn g (secantDomain J))
    (h : ∀ p ∈ secantDomain J, ArgOf (f p) (v p) ∧ ArgOf (g p) (v p)) :
    ∃ n : ℤ, ∀ p ∈ secantDomain J, f p = g p + n * (2 * π) := by
  rcases (secantDomain J).eq_empty_or_nonempty with he | ⟨p0, h0⟩
  · exact ⟨0, fun p hp => by rw [he] at hp; exact hp.elim⟩
  have hc : Convex ℝ (secantDomain J) := by
    have : secantDomain J = J ×ˢ J ∩ {p : ℝ × ℝ | (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) p < 0} := by
      ext p
      simp [secantDomain, sub_neg, and_assoc]
    rw [this]
    exact (hJ.prod hJ).inter (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0)
  have hpi : (0 : ℝ) < 2 * π := by positivity
  set m : ℝ × ℝ → ℝ := fun p => (f p - g p) / (2 * π) with hm
  have hmc : ContinuousOn m (secantDomain J) := (hf.sub hg).div_const _
  have hint : ∀ p ∈ secantDomain J, ∃ n : ℤ, m p = n := fun p hp => by
    obtain ⟨n, hn⟩ := argOf_sub (h p hp).1 (h p hp).2
    exact ⟨n, by simp only [hm, hn, add_sub_cancel_left, mul_div_assoc, div_self hpi.ne', mul_one]⟩
  have key : ∀ a ∈ secantDomain J, ∀ b ∈ secantDomain J, ¬ m a < m b := fun a ha b hb hab => by
    obtain ⟨i, hi⟩ := hint a ha
    obtain ⟨j, hj⟩ := hint b hb
    have hij : i < j := by
      rw [hi, hj] at hab; exact_mod_cast hab
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    obtain ⟨c, hc1, hc2⟩ := hc.isPreconnected.intermediate_value ha hb hmc
      (show (i : ℝ) + 1 / 2 ∈ Icc (m a) (m b) from ⟨by rw [hi]; linarith, by rw [hj]; linarith⟩)
    obtain ⟨l, hl⟩ := hint c hc1
    have h2 : (i : ℝ) < l := by rw [← hl, hc2]; linarith
    have h3 : (l : ℝ) < i + 1 := by rw [← hl, hc2]; linarith
    have h4 : i < l := by exact_mod_cast h2
    have h5 : l < i + 1 := by exact_mod_cast h3
    omega
  obtain ⟨n, hn⟩ := hint p0 h0
  refine ⟨n, fun p hp => ?_⟩
  have e : m p = n := by
    rw [← hn]
    exact le_antisymm (not_lt.1 (key p0 h0 p hp)) (not_lt.1 (key p hp p0 h0))
  have e' : (f p - g p) / (2 * π) = n := e
  rw [div_eq_iff hpi.ne'] at e'
  linarith

/-- **The germ of positions is a germ of passages with heights.** `A` and `U` are two rays of one angle, `U`
following `A` near `s`; the rule at one common fresh time fixes the number of turns between them. -/
theorem sameRead_of_germ (hk : flowing k) {a u : Passage} {s r ε : ℝ} {σ : ℝ → ℝ} (ha : IsPath a)
    (hu : IsPath u) (haI : a.I = univ) (huI : u.I = univ) (hoff : a.offset = u.offset) (hε : 0 < ε)
    (hσ : Fol a.pos u.pos (s - ε) (s + ε) σ) (hsr : σ s = r)
    (hfa : ∀ s₀ s₁ : ℝ, s₀ < s₁ → ∃ x y, s₀ < x ∧ y < s₁ ∧ a.freshInterval x y)
    (hfu : ∀ s₀ s₁ : ℝ, s₀ < s₁ → ∃ x y, s₀ < x ∧ y < s₁ ∧ u.freshInterval x y)
    (hrule : ∀ x y, a.freshAt u x y → a.sameIn u x y → a.matchedIn u k x y) :
    N27_5.SameRead k a u s r := by
  obtain ⟨da, hda, -, -, hia, hla⟩ := ha.arc s (by rw [haI]; trivial)
  obtain ⟨du, hdu, -, -, -, hlu⟩ := hu.arc r (by rw [huI]; trivial)
  have hN : Icc (s - ε) (s + ε) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hcont := hσ.cont.continuousAt hN
  obtain ⟨d, hd, hdN⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hcont.preimage_mem_nhds (show Icc (r - du) (r + du) ∈ 𝓝 (σ s) by
      rw [hsr]; exact Icc_mem_nhds (by linarith) (by linarith)))
  rw [Real.closedBall_eq_Icc] at hdN
  set e := min (min ε da) d with he
  have he0 : 0 < e := lt_min (lt_min hε hda) hd
  set J := Icc (s - e) (s + e) with hJ
  have hsub : ∀ {c : ℝ}, e ≤ c → J ⊆ Icc (s - c) (s + c) := fun hc =>
    Icc_subset_Icc (by linarith) (by linarith)
  have h1 : J ⊆ Icc (s - ε) (s + ε) := hsub ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : J ⊆ Icc (s - da) (s + da) := hsub ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : MapsTo σ J (Icc (r - du) (r + du)) := fun x hx => hdN (hsub (min_le_right _ _) hx)
  have hmono := hσ.mono.mono h1
  have hsc := hσ.cont.mono h1
  have hmaps : MapsTo (fun p : ℝ × ℝ => (σ p.1, σ p.2)) (secantDomain J)
      (secantDomain (Icc (r - du) (r + du))) := fun p hp => ⟨h3 hp.1, h3 hp.2.1, hmono hp.1 hp.2.1 hp.2.2⟩
  have hcp : ContinuousOn (fun p : ℝ × ℝ => (σ p.1, σ p.2)) (secantDomain J) :=
    (hsc.comp continuousOn_fst fun p hp => hp.1).prodMk (hsc.comp continuousOn_snd fun p hp => hp.2.1)
  have hsJ : secantDomain J ⊆ secantDomain (Icc (s - da) (s + da)) := fun p hp =>
    ⟨h2 hp.1, h2 hp.2.1, hp.2.2⟩
  obtain ⟨n, hn⟩ := secants_turn (convex_Icc _ _) (f := Function.uncurry a.arg)
    (g := fun p => u.arg (σ p.1) (σ p.2)) (v := fun p => a.pos p.2 - a.pos p.1)
    (hla.1.mono hsJ) (hlu.1.comp hcp hmaps) (fun p hp => ⟨hla.2 p (hsJ hp), by
      have h4 := hlu.2 _ (hmaps hp)
      rwa [hσ.pos _ (h1 hp.2.1), hσ.pos _ (h1 hp.1)] at h4⟩)
  replace hn : ∀ i ∈ J, ∀ j ∈ J, i < j → a.arg i j = u.arg (σ i) (σ j) + n * (2 * π) :=
    fun i hi j hj hij => hn (i, j) ⟨hi, hj, hij⟩
  -- a common fresh time
  obtain ⟨x1, y1, hx1, hy1, hxy1, -, hf1⟩ := hfa (s - e) s (by linarith)
  have hin : Icc x1 y1 ⊆ Ioo (s - e) s := Icc_subset_Ioo hx1 hy1
  have hinJ : Icc x1 y1 ⊆ J := fun x hx => ⟨(hin hx).1.le, by linarith [(hin hx).2]⟩
  have hx1J := hinJ (left_mem_Icc.2 hxy1.le)
  have hy1J := hinJ (right_mem_Icc.2 hxy1.le)
  obtain ⟨x2, y2, hx2, hy2, hxy2, -, hf2⟩ := hfu (σ x1) (σ y1) (hmono hx1J hy1J hxy1)
  obtain ⟨y, hy⟩ := exists_between hxy2
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hxy1.le (hsc.mono hinJ)
    (show y ∈ Icc (σ x1) (σ y1) from ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hxJ := hinJ hx
  have hxi : s - e < x ∧ x < s + e := ⟨(hin hx).1, by linarith [(hin hx).2]⟩
  have haf : a.fresh x := hf1 x hx
  have huf : u.fresh (σ x) := by rw [hxy]; exact hf2 y ⟨hy.1.le, hy.2.le⟩
  have hpos : u.pos (σ x) = a.pos x := hσ.pos x (h1 hxJ)
  -- the turned passage follows `a` with the same heights
  set u' : Passage := ⟨u.I, u.pos, fun p q => u.arg p q + n * (2 * π), u.offset⟩ with hu'
  have hu'arc : ∀ q, u.localArc q → u'.localArc q := by
    rintro q ⟨c, hc, hI, hcp', hi, hl⟩
    exact ⟨c, hc, hI, hcp', hi, hl.1.add continuousOn_const, fun p hp => argOf_turn (hl.2 p hp) n⟩
  have hsr' : N27_5.SameRead k a u' x (σ x) := by
    refine ⟨ha.ord, ha.cont, hu.ord, hu.cont, J, Icc_mem_nhds hxi.1 hxi.2, by rw [haI]; exact subset_univ _,
      σ, rfl, fun i _ => by show σ i ∈ u.I; rw [huI]; trivial, hmono, hsc,
      fun i hi => hσ.pos i (h1 hi), fun i hi j hj hij => ?_⟩
    show a.offset + chi k * a.arg i j = u.offset + chi k * (u.arg (σ i) (σ j) + n * (2 * π))
    rw [hn i hi j hj hij, hoff]
  have hax : a.localArc x := ha.arc x (by rw [haI]; trivial)
  have hux : u.localArc (σ x) := hu.arc _ (by rw [huI]; trivial)
  obtain ⟨g⟩ := N27_5.Germ.nonempty hk hsr' hax (hu'arc _ hux)
  have hrefl : N27_5.SameRead k a a x x :=
    ⟨ha.ord, ha.cont, ha.ord, ha.cont, J, Icc_mem_nhds hxi.1 hxi.2, by rw [haI]; exact subset_univ _,
      id, rfl, fun i _ => by rw [haI]; trivial, strictMonoOn_id, continuousOn_id, fun _ _ => rfl,
      fun _ _ _ _ _ => rfl⟩
  obtain ⟨g'⟩ := N27_5.Germ.nonempty hk hrefl hax hax
  have haa : a.sameIn a x x :=
    ⟨x - 1, by rw [haI]; trivial, x - 1, by rw [haI]; trivial, by linarith, by linarith, rfl⟩
  have hsame : u.sameIn a (σ x) x := g.sameIn g' haa
  have hsame' : a.sameIn u x (σ x) := by
    obtain ⟨p, hp, q, hq, h4, h5, h6⟩ := hsame
    exact ⟨q, hq, p, hp, h5, h4, h6.symm⟩
  -- the rule at the common fresh time gives the number of turns
  obtain ⟨p, -, q, -, hp, hq, -, hag⟩ := hrule x (σ x) ⟨haf, huf, hpos.symm⟩ hsame'
  have hn0 : (n : ℝ) * (2 * π) = 0 := by
    have hσx : ContinuousAt σ x := hsc.continuousAt (Icc_mem_nhds hxi.1 hxi.2)
    have h7 : ∀ᶠ t in 𝓝 x, q < σ t := hσx.preimage_mem_nhds (Ioi_mem_nhds hq)
    obtain ⟨δ, hδ, hδN⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((h7.and (Ioi_mem_nhds hp)).and (Ioo_mem_nhds hxi.1 hxi.2)))
    rw [Real.closedBall_eq_Icc] at hδN
    set x' := x - δ with hx'
    have hx'm := hδN (show x' ∈ Icc (x - δ) (x + δ) from ⟨le_rfl, by linarith⟩)
    have hx'J : x' ∈ J := ⟨hx'm.2.1.le, hx'm.2.2.le⟩
    have hx'x : x' < x := by linarith
    have hpI : x' ∈ Icc p x := ⟨(show p < x' from hx'm.1.2).le, hx'x.le⟩
    have hqI : σ x' ∈ Icc q (σ x) := ⟨(show q < σ x' from hx'm.1.1).le, (hmono hx'J hxJ hx'x).le⟩
    have h8 := hag x' hpI (σ x') hqI (hσ.pos x' (h1 hx'J)).symm
    -- two later times next to `x'`
    have hc2 : ContinuousWithinAt (fun t => ((x', σ x'), (t, σ t))) (Ioo x' x) x' := by
      have h9 : ContinuousAt σ x' := hsc.continuousAt (Icc_mem_nhds hx'm.2.1 hx'm.2.2)
      exact (continuousAt_const.prodMk (continuousAt_id.prodMk h9)).continuousWithinAt
    have : (𝓝[Ioo x' x] x').NeBot := left_nhdsWithin_Ioo_neBot hx'x
    obtain ⟨t, ht9, ht⟩ := ((hc2.tendsto.eventually h8).and self_mem_nhdsWithin).exists
    have htJ : t ∈ J := ⟨hx'm.2.1.le.trans ht.1.le, ht.2.le.trans hxi.2.le⟩
    have h10 := ht9 hpI hqI ⟨hpI.1.trans ht.1.le, ht.2.le⟩
      ⟨hqI.1.trans (hmono hx'J htJ ht.1).le, (hmono htJ hxJ ht.2).le⟩ ht.1 (hmono hx'J htJ ht.1)
      (hσ.pos x' (h1 hx'J)).symm (hσ.pos t (h1 htJ)).symm
    change a.offset + chi k * a.arg x' t = u.offset + chi k * u.arg (σ x') (σ t) at h10
    rw [hn x' hx'J t htJ ht.1, hoff] at h10
    have hχ := (N27_5.chi_pos' hk).ne'
    have h11 : chi k * ((n : ℝ) * (2 * π)) = 0 := by linear_combination h10
    exact (mul_eq_zero.1 h11).resolve_left hχ
  refine ⟨ha.ord, ha.cont, hu.ord, hu.cont, J, Icc_mem_nhds (by linarith) (by linarith),
    by rw [haI]; exact subset_univ _, σ, hsr, fun i _ => by rw [huI]; trivial, hmono, hsc,
    fun i hi => hσ.pos i (h1 hi), fun i hi j hj hij => ?_⟩
  rw [hn i hi j hj hij, hn0, add_zero, hoff]

/-- The contact rule of two aligned samples at common fresh times. -/
theorem fresh_local (h27 : N28_4Fin.Frozen27_5) (hk : flowing k) (hF : PlaneVersion (sd k) F) {T : PlaneField → Ray}
    (hS : Aligned k F θ z S) (hT : Aligned k F φ w T) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t, (pas k θ z S h).freshAt (pas k φ w T h) s t →
      ∃ (O : Window) (H : Fld O), LocalRule k (fun _ => univ) H (pas k θ z S h) (pas k φ w T h) s t :=
  N29_11Fin.ae_fresh_local2 h27 hk hF θ φ hS.1 hS.2 hT.1 hT.2

theorem sameRead_refl {a : Passage} {k : ℝ} (ha : IsPath a) (haI : a.I = univ) (s : ℝ) :
    N27_5.SameRead k a a s s :=
  ⟨ha.ord, ha.cont, ha.ord, ha.cont, univ, univ_mem, by rw [haI], id, rfl, fun i _ => by rw [haI]; trivial,
    strictMonoOn_id, continuousOn_id, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- **The rule at every paired time, for two rays of the plane.** -/
theorem plane_local (h27 : N28_4Fin.Frozen27_5) (h28 : N28_4Fin.Frozen28_2) (hk : flowing k) (hF : PlaneVersion (sd k) F)
    (hS : Aligned k F θ z S) {T : PlaneField → Ray} (hT : Aligned k F φ w T) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t, (pas k θ z S h).pairedAt (pas k φ w T h) s t →
      ∃ (O : Window) (H : Fld O), N27_5.Copy k (fun _ => univ) H (pas k θ z S h) (pas k φ w T h) s t := by
  rcases le_or_gt k (8/3) with hk' | hk'
  · filter_upwards [fresh_local h27 hk hF hS hT, hS.2, hT.2, ae_ray hk hF θ z, ae_ray hk hF φ w,
      ae_injective hk hk' hF θ z, ae_injective hk hk' hF φ w] with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy h2 h3 s t hp
    obtain ⟨a1, a2, a3, a4, -⟩ := pas_facts hx hi
    obtain ⟨b1, b2, b3, b4, -⟩ := pas_facts hy hj
    have hfr : (pas k θ z S h).freshAt (pas k φ w T h) s t :=
      ⟨(a4 s).2 (fr_of_ridge (hx.ridge z) (hx.ne_seed s) fun r hr he => hr.ne (h2 he)),
        (b4 t).2 (fr_of_ridge (hy.ridge w) (hy.ne_seed t) fun r hr he => hr.ne (h3 he)), hp.2.2⟩
    obtain ⟨O, H, hL⟩ := h1 s t hfr
    refine ⟨O, H, O, _, _, s, t, le_rfl, hfr, sameRead_refl a3 a1 s, sameRead_refl b3 b1 t, ?_⟩
    rw [N21_2.restrictField_self]
    exact hL
  have hc : (sd k).ρ < avoid (sd k).q := by
    rw [rho_flow]
    show 2 - k < k / 2 - 2
    linarith
  have hrep := (h28 (sd k) (good hk) hk.2 hc).1
  have hG := (N28_4Fin.graph28_3 h27 h28 hk).1
  set q := TopologicalSpace.denseSeq ℂ with hq
  have hq' : DenseRange q := TopologicalSpace.denseRange_denseSeq ℂ
  have htwin : ∀ (ψ : ℝ) (c : ℂ) (i : ℕ), ∃ R, Aligned k F ψ (q i + c) R := fun ψ c i => by
    obtain ⟨R, -, h1, h2⟩ := exists_ray_sample hk hF ψ (q i + c)
    exact ⟨R, h1, h2⟩
  choose U hU using htwin θ z
  choose V hV using htwin φ w
  have hsame : ∀ (ψ : ℝ) (c : ℂ) (R : PlaneField → Ray) (W : ℕ → PlaneField → Ray), Aligned k F ψ c R →
      (∀ i, Aligned k F ψ (q i + c) (W i)) → ∀ᵐ h ∂plaw (sd k), ∀ s, ∃ i r,
        (pas k ψ (q i + c) (W i) h).fresh r ∧
          N27_5.SameRead k (pas k ψ c R h) (pas k ψ (q i + c) (W i) h) s r := by
    intro ψ c R W hR hW
    filter_upwards [ae_twin hk hG hF hrep ψ hq' c, hR.2, ae_all_iff.2 fun i => (hW i).2, ae_ray hk hF ψ c,
      ae_all_iff.2 fun i => ae_ray hk hF ψ (q i + c), ae_all_iff.2 fun i => fresh_local h27 hk hF hR (hW i)]
      with h h1 ⟨j, hj⟩ h2 h3 h4 h5 s
    obtain ⟨i, r, hfr, ε, hε, σ, hσr, hσ⟩ := h1 s
    obtain ⟨j', hj'⟩ := h2 i
    obtain ⟨a1, a2, a3, -, a5⟩ := pas_facts h3 hj
    obtain ⟨b1, b2, b3, b4, b5⟩ := pas_facts (h4 i) hj'
    refine ⟨i, r, (b4 r).2 hfr, sameRead_of_germ hk a3 b3 a1 b1 rfl hε (by rwa [a2, b2]) hσr a5 b5
      fun x y hxy hs => ?_⟩
    obtain ⟨O, H, hL⟩ := h5 i x y hxy
    exact (hL.1 hs).1
  filter_upwards [hsame θ z S U hS hU, hsame φ w T V hT hV, hS.2, hT.2, ae_ray hk hF θ z, ae_ray hk hF φ w,
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => fresh_local h27 hk hF (hU i) (hV j)]
    with h h1 h2 ⟨i0, hi0⟩ ⟨j0, hj0⟩ hx hy h3 s t hp
  obtain ⟨i, r, hfr, sr1⟩ := h1 s
  obtain ⟨j, v, hfv, sr2⟩ := h2 t
  obtain ⟨-, a2, a3, -, -⟩ := pas_facts hx hi0
  obtain ⟨-, b2, b3, -, -⟩ := pas_facts hy hj0
  have hpos : (pas k θ (q i + z) (U i) h).pos r = (pas k φ (q j + w) (V j) h).pos v := by
    have e : ∀ {a u : Passage} {s r : ℝ}, N27_5.SameRead k a u s r → u.pos r = a.pos s := by
      rintro a u s r ⟨-, -, -, -, I, hI, -, f, hf, -, -, -, hpos, -⟩
      rw [← hf]; exact hpos s (mem_of_mem_nhds hI)
    rw [e sr1, e sr2, hp.2.2]
  have hfA : (pas k θ (q i + z) (U i) h).freshAt (pas k φ (q j + w) (V j) h) r v := ⟨hfr, hfv, hpos⟩
  obtain ⟨O, H, hL⟩ := h3 i j r v hfA
  refine ⟨O, H, O, _, _, r, v, le_rfl, hfA, sr1, sr2, ?_⟩
  rw [N21_2.restrictField_self]
  exact hL

section Proper

open IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N29_11Fin

theorem sameRead_congr {k : ℝ} {a a' u : Passage} {s r : ℝ} (h : N27_5.SameRead k a' u s r)
    (ho : OrdConnected a.I) (hc : ContinuousOn a.pos a.I)
    (hN : ∃ N ∈ 𝓝 s, N ⊆ a.I ∧ (∀ i ∈ N, a.pos i = a'.pos i) ∧
      ∀ i ∈ N, ∀ j ∈ N, i < j → a.offset + chi k * a.arg i j = a'.offset + chi k * a'.arg i j) :
    N27_5.SameRead k a u s r := by
  obtain ⟨-, -, huo, huc, I, hI, -, f, hfs, hm, hsm, hfc, hpos, hh⟩ := h
  obtain ⟨N, hNn, hNa, hN1, hN2⟩ := hN
  exact ⟨ho, hc, huo, huc, I ∩ N, inter_mem hI hNn, inter_subset_right.trans hNa, f, hfs,
    hm.mono_left inter_subset_left, hsm.mono inter_subset_left, hfc.mono inter_subset_left,
    fun i hi => (hpos i hi.1).trans (hN1 i hi.2).symm,
    fun i hi j hj hij => (hN2 i hi.2 j hj.2 hij).trans (hh i hi.1 j hj.1 hij)⟩

/-- The rule compares heights of the two passages only. -/
theorem meetRule_shift (a b : Passage) (k c s t : ℝ) :
    MeetRule k { a with offset := a.offset + c } { b with offset := b.offset + c } s t ↔ MeetRule k a b s t := by
  have h1 : ∀ x y : ℝ, (a.offset + c + x = b.offset + c + y) = (a.offset + x = b.offset + y) := fun x y => by
    rw [add_right_comm, add_right_comm b.offset, add_left_inj]
  have h2 : b.offset + c - (a.offset + c) = b.offset - a.offset := add_sub_add_right_eq_sub _ _ _
  simp only [MeetRule, Passage.rule, Passage.signed, Flattening.gap, Passage.raises, Passage.matchedIn,
    Passage.matchedOut, Passage.agreesOn, h1, h2]
  exact Iff.rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {U O : Window} {m : ℂ → ℝ}

/-- A constant moved from the angle to the field, at any seed. -/
theorem onSheet_shiftz (hp : p.good) (hG : Greenian U) (hUt : U ≠ ⊤) (hc : IsConnected (points U))
    (hm : Harmonic (points U) m) {θ θ' d : ℝ} (hθ : θ' * p.σ + d = θ * p.σ)
    {h : Ω → Fld U} {γ : Ω → Ray} (hh : HasLawOn P h (gffLaw U m)) {l : Sheet}
    (hs : RaySample (.proper U m) p P l.z θ h γ) (hO : O ≤ U) (hlO : l.over O) :
    OnSheet P p.q (.proper U fun w => m w + d) p θ' (fun x => shift (h x) d) γ O l := by
  have hsm : Measurable fun h : Fld U => shift h d := N25_2.measurable_add_fld _
  have hfit : (Background.proper U fun w => m w + d).fits p :=
    ⟨Or.inl ⟨hG, hUt, fun x hx => (hm x hx).add (InnerProductSpace.harmonicAt_const d), rfl⟩, hc,
      fun h => absurd h hUt⟩
  refine ⟨hp, rfl, hfit, ⟨hsm.comp_aemeasurable hh.1, ?_⟩, ?_, hO, hlO⟩
  · show P.map (fun x => shift (h x) d) = (Background.proper U fun w => m w + d).law
    have h2 : (Background.proper U fun w => m w + d).law = gffLaw U fun w => m w + d := ite_eq_right hUt
    rw [h2, ← gffLaw_shift hG (N25_2.continuousOn_of_harmonic hm), ← hh.2,
      AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable hh.1]
    rfl
  · refine ⟨hs.1, hs.2.1, ?_⟩
    have h1 := hs.2.2
    dsimp only at h1 ⊢
    rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hUt)] at h1
    rw [ite_eq_right (show ¬ (Background.proper U fun w => m w + d).U = ⊤ from hUt)]
    have e1 : (fun x => (γ x, moveField (around U l.z) l.z (θ' * p.σ) (shift (h x) d))) =
        fun x => (γ x, moveField (around U l.z) l.z (θ * p.σ) (h x)) := by
      funext x
      rw [moveField_shift around_maps, hθ]
    have e2 : (fun w => m (w + l.z) + d + θ' * p.σ) = fun w => m (w + l.z) + θ * p.σ := by
      funext w; rw [add_assoc, add_comm d, hθ]
    show HasLawOn P (fun x => (γ x, moveField (around U l.z) l.z (θ' * p.σ) (shift (h x) d)))
      (maximal p (around U l.z) fun w => m (w + l.z) + d + θ' * p.σ)
    rw [e1, e2]
    exact h1

/-- The rule of 27.5 under a coupling, on one disc, at any seed. -/
theorem rule_coupledz (hp : p.good) (hk : p.q < 4) (hG : Greenian U) (hUt : U ≠ ⊤)
    (hc : IsConnected (points U)) (hm : Harmonic (points U) m) [IsProbabilityMeasure P]
    {h : Ω → Fld U} (hh : HasLawOn P h (gffLaw U m)) {z : ℂ} {φ φ' : ℝ} {x : Ω → Ray} {T : PlaneField → Ray}
    (hs : RaySample (.proper U m) p P z φ h x) (hT : RaySample (.plane p.r) p (plaw p) z φ id T) {N : ℤ}
    (hφ : φ' * p.σ = φ * p.σ + N * p.r) {J : Measure (Ω × PlaneField)} [IsProbabilityMeasure J]
    (h1 : J.map Prod.fst = P) (h2 : J.map Prod.snd ≪ plaw p) (q : (ℚ × ℚ) × ℚ) (M : ℤ) (hq : 0 < (q.2 : ℝ))
    (h0 : z ∉ Metric.ball (ratC q.1) (q.2 : ℝ)) (hqU : rb q ≤ U) :
    ∀ᵐ w ∂J, (discSheet z (ratC q.1) M).field (rb q) p (shift (h w.1) (-(N * p.r))) =
        (discSheet z (ratC q.1) M).field (rb q) p w.2 → ∀ (m n : ℤ) (s t : ℝ),
        (Passage.fromRay U z (x w.1) p φ' m).freshAt (Passage.fromRay ⊤ z (T w.2) p φ n) s t →
        (Passage.fromRay U z (x w.1) p φ' m).pos s ∈ points (rb q) →
        (discSheet z (ratC q.1) M).marked U (x w.1) s m → (discSheet z (ratC q.1) M).marked ⊤ (T w.2) t n →
          LocalRule p.q (fun _ => univ) ((discSheet z (ratC q.1) M).field (rb q) p (shift (h w.1) (-(N * p.r))))
            (Passage.fromRay U z (x w.1) p φ' m) (Passage.fromRay ⊤ z (T w.2) p φ n) s t := by
  have := isProb_plaw hp
  have hov : (discSheet z (ratC q.1) M).over (rb q) := discSheet_over hq h0 M
  have ha := onSheet_shiftz (θ' := φ') (d := -(N * p.r)) (l := discSheet z (ratC q.1) M) hp hG hUt hc hm
    (by rw [hφ]; ring) hh hs hqU hov
  have hb : OnSheet (plaw p) p.q (.plane p.r) p φ id T (rb q) (discSheet z (ratC q.1) M) :=
    ⟨hp, rfl, planeFits hp, ⟨aemeasurable_id, Measure.map_id⟩, hT, le_top, hov⟩
  refine ae_of_couplings P (plaw p) J (h1 ▸ Measure.AbsolutelyContinuous.rfl) h2 fun Q hQ hQ1 hQ2 => ?_
  exact N27_5Closed.n27_5 Q p.q (rb q) (.proper U fun w => m w + -(N * p.r)) (.plane p.r) p p
    (discSheet z (ratC q.1) M) (discSheet z (ratC q.1) M) φ' φ (fun w => shift (h w.1) (-(N * p.r)))
    (fun w => w.2) (fun w => x w.1) (fun w => T w.2) ⟨hp.1, hk⟩ hQ (onSheet_comp measurable_fst hQ1 ha)
    (onSheet_comp (X := Prod.snd) measurable_snd hQ2 hb) (fun _ => univ) (N29_1.typical_univ p.q)

/-- **The number of turns is read by the local rule**, at any seed. -/
theorem turns_eqz {θ θ' k : ℝ} {N : ℤ} {z : ℂ} {V V' : Window} {γ δ : Ray} {T : ℝ} (hr : 0 < p.r)
    (hθ : θ' * p.σ = θ * p.σ + N * p.r)
    (h : N28_2Fin.Fine (around V z) γ) (h' : N28_2Fin.Fine (around V' z) δ)
    (hT : T ∈ N25_6Fin.Alive (around V z) γ) (hT' : T ∈ N25_6Fin.Alive (around V' z) δ)
    (he : ∀ t ≤ T, N25_6Fin.posAt (around V' z) δ t = N25_6Fin.posAt (around V z) γ t) {W : Window}
    (hW : ∀ t < T, N25_6Fin.posAt (around V z) γ t + z ∈ points W)
    {f : (q : (ℚ × ℚ) × ℚ) → ℤ → Fld (rb q)}
    (hrule : ∀ (q : (ℚ × ℚ) × ℚ) (M : ℤ), 0 < (q.2 : ℝ) → z ∉ Metric.ball (ratC q.1) (q.2 : ℝ) →
      rb q ≤ W → ∀ (m n : ℤ) (s t : ℝ),
        (Passage.fromRay V z γ p θ' m).freshAt (Passage.fromRay V' z δ p θ n) s t →
        (Passage.fromRay V z γ p θ' m).pos s ∈ points (rb q) →
        (discSheet z (ratC q.1) M).marked V γ s m → (discSheet z (ratC q.1) M).marked V' δ t n →
          LocalRule k (fun _ => univ) (f q M) (Passage.fromRay V z γ p θ' m) (Passage.fromRay V' z δ p θ n) s t) :
    ∀ t ≤ T, Ray.logPath (around V z) γ t = deck N (Ray.logPath (around V' z) δ t) := by
  obtain ⟨J, hJ⟩ := exists_turns h h' hT hT' he
  suffices e : J = N by rw [← e]; exact hJ
  obtain ⟨r, u, -, hru, huT, hfr⟩ := h.exists_fresh (p := p) (θ := θ') (j := 0) (s₀ := T - 1) hT (by linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_between hru
  have hsT : s < T := hs2.trans huT
  have hsA := N28_2Fin.low_alive hT hsT.le
  have hsA' := N28_2Fin.low_alive hT' hsT.le
  set a := Passage.fromRay V z γ p θ' 0 with ha
  set b := Passage.fromRay V' z δ p θ J with hb
  have hpos : ∀ t ≤ T, a.pos t = b.pos t := fun t ht => by
    rw [ha, hb, h.pos_eq (N28_2Fin.low_alive hT ht), h'.pos_eq (N28_2Fin.low_alive hT' ht), he t ht]
  have haf : a.fresh s := hfr.2.2 s ⟨hs1.le, hs2.le⟩
  have hbf : b.fresh s := by
    refine ⟨(h'.isPath (p := p) (θ := θ) (j := J)).arc s hsA', ⟨hsA', mem_Iic.2 le_rfl⟩, fun B hB hc => ?_⟩
    refine haf.2.2 B hB ?_
    rw [hpos s hsT.le]
    refine closure_mono ?_ hc
    rintro _ ⟨t, ⟨⟨-, ht⟩, htB⟩, rfl⟩
    have ht' : t ≤ s := ht
    exact ⟨t, ⟨⟨N28_2Fin.low_alive hsA ht', ht⟩, htB⟩, hpos t (ht'.trans hsT.le)⟩
  have hap : a.pos s = N25_6Fin.posAt (around V z) γ s + z := by rw [ha, h.pos_eq hsA]
  obtain ⟨q, ρ, hρ, hB, h0, hx⟩ := exists_ratball W.isOpen (z := z) (hW s hsT) (by
    intro e
    exact h.ne_zero hsA (by simpa using e))
  have hxW : a.pos s ∈ points (rb (q, ρ)) := by
    rw [hap]; show _ ∈ points (ballWin _ _); rw [N28_2Fin.points_ball]; exact hx
  obtain ⟨M, hM⟩ := exists_marked hρ h0 h hsA (by rw [h.atPoint_eq (p := p) (θ := θ') (j := 0) hsA]; exact hxW) 0
  have hM' : (discSheet z (ratC q) M).marked V' δ s J := by
    show (discSheet z (ratC q) M).log (Ray.atPoint V' z δ s) = deck J (Ray.logPath (around V' z) δ s)
    rw [← hJ s hsT.le, h'.atPoint_eq (p := p) (θ := θ) (j := J) hsA']
    show (discSheet z (ratC q) M).log (b.pos s) = _
    rw [← hpos s hsT.le, ← h.atPoint_eq hsA]
    refine Eq.trans hM ?_
    show Ray.logPath (around V z) γ s + fullTurn * (0 : ℤ) * Complex.I = _
    simp
  have hsub : rb (q, ρ) ≤ W := by
    show points (ballWin _ _) ⊆ points W; rw [N28_2Fin.points_ball]; exact hB
  have hL := hrule (q, ρ) M hρ h0 hsub 0 J s s ⟨haf, hbf, hpos s hsT.le⟩ hxW hM hM'
  have harg : ∀ x y, x < y → y ≤ s → a.arg x y = b.arg x y := fun x y hxy hy => by
    have hv : ∀ t ≤ T, (deck 0 ∘ Ray.logPath (around V z) γ) t = (deck J ∘ Ray.logPath (around V' z) δ) t :=
      fun t ht => by
        show Ray.logPath (around V z) γ t + fullTurn * (0 : ℤ) * Complex.I = _
        rw [hJ t ht]; simp
    have h1 := secants_eq (c := 0) (h'.logArc J) (h.logArc 0) hT' hT
      (fun t ht => by rw [sub_zero]; exact hv t ht) hxy (hy.trans hsT.le)
    show logSecants _ (deck 0 ∘ Ray.logPath (around V z) γ) x y + expTurn ((deck 0 ∘ Ray.logPath (around V z) γ) x)
        ((deck 0 ∘ Ray.logPath (around V z) γ) y) = logSecants _ (deck J ∘ Ray.logPath (around V' z) δ) x y + _
    rw [hv x (hxy.le.trans (hy.trans hsT.le)), hv y (hy.trans hsT.le)]
    congr 1
  have hoff := offset_of_rule (fun t ht => N28_2Fin.low_alive hsA ht) (fun t ht => N28_2Fin.low_alive hsA' ht)
    (fun t ht => hpos t (ht.trans hsT.le)) harg hL
  have h8 : -θ' * p.σ - ((0 : ℤ) : ℝ) * p.r = -θ * p.σ - (J : ℝ) * p.r := hoff
  have h9 : ((J : ℝ) - N) * p.r = 0 := by push_cast at h8; linarith
  have h10 := (mul_eq_zero.1 h9).resolve_right hr.ne'
  exact_mod_cast sub_eq_zero.1 h10

/-- Countably many windows see the past of a live time. -/
theorem exists_windows {V : Window} {γ : Ray} (hrg : N25_1Fin.Rg p V γ) (hfi : N28_2Fin.Fine V γ) {v : ℝ}
    (hv : v ∈ N25_6Fin.Alive V γ) :
    ∃ a b, N28_4Fin.Pr (cw a) (cw b) ∧ insideCompactly (cw b) V ∧ ∀ q ≤ v, N25_6Fin.posAt V γ q ∈ points (cw a) := by
  obtain ⟨n, hvn, -, hpos⟩ := hfi.at_live hv
  have hKO : (γ n).trace v ⊆ points V := by
    rintro _ (rfl | ⟨q, hq, rfl⟩)
    · have h1 := (hrg.adm n).tendsto
      exact subset_closure.trans (hrg.ex.1 n).1.2.2.2 (hrg.ex.1 n).1.1
    · exact hfi.walks.inside n q (le_trans hq hvn)
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_cw ((hrg.adm n).compact_trace v)
    (connected_trace (hrg.adm n).tendsto (hrg.adm n).continuous_η v) V.isOpen hKO
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_cw (compact_cw a) ha2.closure V.isOpen ha3
  have h0a : (0 : ℂ) ∈ points (cw a) := ha1 (mem_insert _ _)
  refine ⟨a, b, ⟨h0a, ha2, hb2, ⟨compact_cw a, hb1⟩, compact_cw b⟩, ⟨compact_cw b, hb3⟩, fun q hq => ?_⟩
  rw [hpos q hq]
  exact ha1 (mem_insert_of_mem _ ⟨q, hq, rfl⟩)

/-- Two rays of the proper domain: the rule and the matching at every common point which both reach
inside one fixed pair of windows around each start. -/
theorem pair_rule (hk : flowing k) (h27 : N28_4Fin.Frozen27_5) (h28 : N28_4Fin.Frozen28_2)
    (hF : PlaneVersion (sd k) F) (hPG : PlaneGraph (sd k)) {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ}
    (hG : Greenian U) (hUt : U ≠ ⊤) (hc : IsConnected (points U)) (hm : Harmonic (points U) m)
    {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray} [IsProbabilityMeasure P] (hh : HasLawOn P h (gffLaw U m))
    (hs : ∀ i, RaySample (.proper U m) (sd k) P (z i) (θ i) h fun x => γ x i)
    {S : Fin 2 → PlaneField → Ray} (hS : ∀ i, Aligned k F (θ i) (z i) (S i))
    (hpr : ∀ i, ∀ᵐ x ∂P, Rg (sd k) (around U (z i)) (γ x i) ∧
      N28_2Fin.Fine (around U (z i)) (γ x i) ∧
      ∀ a b, N28_4Fin.Pr (cw a) (cw b) → insideCompactly (cw b) (around U (z i)) →
        N28_4Fin.lg hk hPG (cw a) (cw b) (reduceField (sd k).r
          (restrictField (cw b) (moveField (around U (z i)) (z i) (θ i * (sd k).σ) (h x)))) =
          (Ray.stop (around U (z i)) (cw a) (γ x i)).exitPath (cw a))
    (a b : Fin 2 → Finset (ℕ × ℕ)) (hP : ∀ i, N28_4Fin.Pr (cw (a i)) (cw (b i)))
    (hI : ∀ i, insideCompactly (cw (b i)) (around U (z i))) :
    ∀ᵐ x ∂P, ∀ v : Fin 2 → ℝ, (∀ i, v i ∈ N25_6Fin.Alive (around U (z i)) (γ x i)) →
      (∀ i, ∀ q ≤ v i, N25_6Fin.posAt (around U (z i)) (γ x i) q ∈ points (cw (a i))) →
      ∀ i j : Fin 2, ∀ s t, s < v i → t < v j →
        (Passage.fromRay U (z i) (γ x i) (sd k) (θ i) 0).pairedAt
          (Passage.fromRay U (z j) (γ x j) (sd k) (θ j) 0) s t →
        MeetRule k (Passage.fromRay U (z i) (γ x i) (sd k) (θ i) 0)
          (Passage.fromRay U (z j) (γ x j) (sd k) (θ j) 0) s t := by
  have hp := N28_4Fin.good hk
  set O := uw z (fun i => cw (b i)) with hOd
  have hO : insideCompactly O U := inside_uw hI
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hVW : ∀ i, cw (a i) ≤ cw (b i) := fun i => subset_closure.trans (hP i).2.2.2.1.2
  have hW0 : ∀ i, (0 : ℂ) ∈ points (cw (b i)) := fun i => hVW i (hP i).1
  have hne : (points O).Nonempty := ⟨0 + z 0, maps_uw z (fun i => cw (b i)) 0 0 (hW0 0)⟩
  have := isProb_plaw hp
  have hac : P.map (fun x => pfp (sd k) O (h x)) ≪ (plaw (sd k)).map (pfp (sd k) O) := by
    have h1 := pfp_ac hp hG hm hO hne
    rw [← hh.2, AEMeasurable.map_map_of_aemeasurable (measurable_pfp hp hne hOU).aemeasurable hh.1] at h1
    exact h1
  obtain ⟨J, hJ, hJ1, hJ2, hJe, hJx, -⟩ := exists_conditional_sample P (plaw (sd k))
    ((measurable_pfp hp hne hOU).comp_aemeasurable hh.1) (measurable_pfp hp hne le_top) hac
  refine hJx (fun w => ∀ v : Fin 2 → ℝ, (∀ i, v i ∈ N25_6Fin.Alive (around U (z i)) (γ w.1 i)) →
      (∀ i, ∀ q ≤ v i, N25_6Fin.posAt (around U (z i)) (γ w.1 i) q ∈ points (cw (a i))) →
      ∀ i j : Fin 2, ∀ s t, s < v i → t < v j →
        (Passage.fromRay U (z i) (γ w.1 i) (sd k) (θ i) 0).pairedAt
          (Passage.fromRay U (z j) (γ w.1 j) (sd k) (θ j) 0) s t →
        MeetRule k (Passage.fromRay U (z i) (γ w.1 i) (sd k) (θ i) 0)
          (Passage.fromRay U (z j) (γ w.1 j) (sd k) (θ j) 0) s t) ?_ |>.mono fun x ⟨_, hx⟩ => hx
  have hg : ∀ᵐ g ∂plaw (sd k), ∀ i,
      (∀ a' b', N28_4Fin.Pr (cw a') (cw b') →
        N28_4Fin.lg hk hPG (cw a') (cw b') ((nf (sd k).r (z i) (θ i * (sd k).σ) g).part (cw b')) =
          (ray F (θ i) (z i) g).exitPath (cw a')) ∧
      N28_4Fin.Nice (ray F (θ i) (z i) g) ∧
      ∃ j : ℤ, S i g = ((ray F (θ i) (z i) g).addIndex j).sequence :=
    ae_all_iff.2 fun i => (N28_4Fin.ae_plane_local hk hPG hF (θ i) (z i)).and
      ((ae_ray hk hF (θ i) (z i)).and (hS i).2)
  have hloc : ∀ᵐ g ∂plaw (sd k), ∀ i j : Fin 2, ∀ s t,
      (pas k (θ i) (z i) (S i) g).pairedAt (pas k (θ j) (z j) (S j) g) s t →
      ∃ (O' : Window) (H : Fld O'), N27_5.Copy k (fun _ => univ) H (pas k (θ i) (z i) (S i) g)
        (pas k (θ j) (z j) (S j) g) s t :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => plane_local h27 h28 hk hF (hS i) (hS j)
  have hrule : ∀ᵐ w ∂J, ∀ (N : ℤ) (i : Fin 2) (q : (ℚ × ℚ) × ℚ) (M : ℤ), 0 < (q.2 : ℝ) →
      z i ∉ Metric.ball (ratC q.1) (q.2 : ℝ) → rb q ≤ U →
        (discSheet (z i) (ratC q.1) M).field (rb q) (sd k) (shift (h w.1) (-(N * (sd k).r))) =
        (discSheet (z i) (ratC q.1) M).field (rb q) (sd k) w.2 → ∀ (m' n : ℤ) (s t : ℝ),
        (Passage.fromRay U (z i) (γ w.1 i) (sd k) (θ i + N * (sd k).r / (sd k).σ) m').freshAt
          (Passage.fromRay ⊤ (z i) (S i w.2) (sd k) (θ i) n) s t →
        (Passage.fromRay U (z i) (γ w.1 i) (sd k) (θ i + N * (sd k).r / (sd k).σ) m').pos s ∈ points (rb q) →
        (discSheet (z i) (ratC q.1) M).marked U (γ w.1 i) s m' →
        (discSheet (z i) (ratC q.1) M).marked ⊤ (S i w.2) t n →
          LocalRule (sd k).q (fun _ => univ)
            ((discSheet (z i) (ratC q.1) M).field (rb q) (sd k) (shift (h w.1) (-(N * (sd k).r))))
            (Passage.fromRay U (z i) (γ w.1 i) (sd k) (θ i + N * (sd k).r / (sd k).σ) m')
            (Passage.fromRay ⊤ (z i) (S i w.2) (sd k) (θ i) n) s t := by
    rw [ae_all_iff]; intro N
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro M
    by_cases hq : 0 < (q.2 : ℝ) ∧ z i ∉ Metric.ball (ratC q.1) (q.2 : ℝ) ∧ rb q ≤ U
    · have hσ : (sd k).σ ≠ 0 := (N27_5.chi_pos' hk).ne'
      exact (rule_coupledz hp hk.2 hG hUt hc hm hh (hs i) (hS i).1 (by field_simp) hJ1 hJ2 q M hq.1
        hq.2.1 hq.2.2).mono fun _ hz _ _ _ => hz
    · exact ae_of_all _ fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hq
  have hpr' : ∀ᵐ w ∂J, ∀ i, _ := ae_of_ae_map measurable_fst.aemeasurable (hJ1.symm ▸ ae_all_iff.2 hpr)
  filter_upwards [hJe, hpr', ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hg),
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hloc), hrule] with w hz1 hz2 hz3 hz4 hz5
  intro v hv hva i₀ j₀ s t hsv htv hpair
  obtain ⟨N, hN⟩ := fields_rel hp hne (h := h w.1) (g := w.2) hz1
  set A : Fin 2 → Passage := fun i => Passage.fromRay U (z i) (γ w.1 i) (sd k) (θ i) 0 with hA
  set C : Fin 2 → Passage := fun i =>
    Passage.fromRay U (z i) (γ w.1 i) (sd k) (θ i + N * (sd k).r / (sd k).σ) 0 with hC
  set B : Fin 2 → Passage := fun i => pas k (θ i) (z i) (S i) w.2 with hB
  have hσ : (sd k).σ ≠ 0 := (N27_5.chi_pos' hk).ne'
  -- the turned passage of each ray agrees with the plane passage up to the exit
  have agree : ∀ i, ∃ τ, v i < τ ∧ (∀ q ≤ τ, (B i).pos q = (C i).pos q) ∧
      (∀ x y, x < y → y ≤ τ →
        (C i).offset + chi k * (C i).arg x y = (B i).offset + chi k * (B i).arg x y) ∧
      IsPath (C i) ∧ Iic τ ⊆ (C i).I ∧ IsPath (B i) ∧ (B i).I = univ := by
    intro i
    obtain ⟨y1, y2, y3⟩ := hz2 i
    obtain ⟨g1, gn, j, gj⟩ := hz3 i
    have hV' : insideCompactly (cw (a i)) (around U (z i)) :=
      ⟨(hP i).2.2.2.1.1, (hP i).2.2.2.1.2.trans (subset_closure.trans (hI i).2)⟩
    have hWV : cw (b i) ≤ around U (z i) := subset_closure.trans (hI i).2
    have hred : reduceField (sd k).r
        (restrictField (cw (b i)) (moveField (around U (z i)) (z i) (θ i * (sd k).σ) (h w.1))) =
        (nf (sd k).r (z i) (θ i * (sd k).σ) w.2).part (cw (b i)) := by
      rw [N28_4Fin.part_nf (N21_2.seed_r_pos hp),
        ← rd_pf (U := U) (O := O) hk hne hOU hWV around_maps (maps_uw z (fun i => cw (b i)) i) (h w.1),
        ← rd_pf (U := ⊤) (V := ⊤) (O := O) hk hne le_top le_top (N28_4Fin.maps_top (z i))
          (maps_uw z (fun i => cw (b i)) i) w.2]
      exact congrArg (rd k (cw (b i)) (z i) (θ i * (sd k).σ)) hz1.symm
    have hexit : (Ray.stop (around U (z i)) (cw (a i)) (γ w.1 i)).exitPath (cw (a i)) =
        (ray F (θ i) (z i) w.2).exitPath (cw (a i)) := by
      rw [← y3 (a i) (b i) (hP i) (hI i), ← g1 (a i) (b i) (hP i), hred]
    obtain ⟨τ, hτ, heq, hout, hin⟩ := same_of_exit y1 y2 (hP i).1 hV' gn hexit
    have hvτ : v i < τ := by
      by_contra hcon
      exact hout (hva i τ (not_lt.1 hcon))
    have hfine : N28_2Fin.Fine (around ⊤ (z i)) (S i w.2) := by rw [gj]; exact gn.fine j (z i)
    have halive : N25_6Fin.Alive (around ⊤ (z i)) (S i w.2) = univ := by rw [gj]; exact gn.alive j (z i)
    have hτ' : τ ∈ N25_6Fin.Alive (around ⊤ (z i)) (S i w.2) := by rw [halive]; trivial
    have hpos : ∀ q ≤ τ, N25_6Fin.posAt (around ⊤ (z i)) (S i w.2) q =
        N25_6Fin.posAt (around U (z i)) (γ w.1 i) q := fun q hq => by
      rw [gj, gn.posAt]; exact heq q hq
    have hturn : ∀ q ≤ τ, Ray.logPath (around U (z i)) (γ w.1 i) q =
        deck N (Ray.logPath (around ⊤ (z i)) (S i w.2) q) := by
      refine turns_eqz (k := (sd k).q) (p := sd k) (θ := θ i) (θ' := θ i + N * (sd k).r / (sd k).σ) (N := N) (z := z i)
        (V := U) (V' := ⊤) (W := O) (T := τ)
        (f := fun q M => (discSheet (z i) (ratC q.1) M).field (rb q) (sd k) (shift (h w.1) (-(N * (sd k).r))))
        (N21_2.seed_r_pos hp) (by field_simp) y2 hfine hτ hτ' hpos
        (fun q hq => maps_uw z (fun i => cw (b i)) i _ (hVW i (hin q hq))) ?_
      intro q M hq0 h0 hqO m' n' s' t'
      exact hz5 N i q M hq0 h0 (hqO.trans hOU) (field_congr hqO hOU le_top hN) m' n' s' t'
    have hlow := N28_2Fin.low_alive hτ
    have hposP : ∀ q ≤ τ, (B i).pos q = (C i).pos q := fun q hq => by
      have e1 : (B i).pos q = N25_6Fin.posAt (around ⊤ (z i)) (S i w.2) q + z i :=
        hfine.pos_eq (by rw [halive]; trivial)
      have e2 : (C i).pos q = N25_6Fin.posAt (around U (z i)) (γ w.1 i) q + z i := y2.pos_eq (hlow hq)
      rw [e1, e2, hpos q hq]
    refine ⟨τ, hvτ, hposP, fun x y hxy hy => ?_, y2.isPath, hlow, hfine.isPath, ?_⟩
    swap
    · exact halive
    have hxτ : x ≤ τ := hxy.le.trans hy
    have hls : logSecants (N25_6Fin.Alive (around U (z i)) (γ w.1 i))
          (deck 0 ∘ Ray.logPath (around U (z i)) (γ w.1 i)) x y =
        logSecants (N25_6Fin.Alive (around ⊤ (z i)) (S i w.2))
          (deck N ∘ Ray.logPath (around ⊤ (z i)) (S i w.2)) x y := by
      refine secants_eq (c := 0) (hfine.logArc N) (y2.logArc 0) hτ' hτ (fun q hq => ?_) hxy hy
      show Ray.logPath (around U (z i)) (γ w.1 i) q + fullTurn * (0 : ℤ) * Complex.I = _ - 0
      rw [show (deck N ∘ Ray.logPath (around ⊤ (z i)) (S i w.2)) q =
        Ray.logPath (around U (z i)) (γ w.1 i) q from (hturn q hq).symm]
      simp
    have harg : (C i).arg x y = (B i).arg x y + N * (2 * π) := by
      have e0 : ∀ u : ℂ, deck 0 u = u := fun u => by simp [deck]
      show logSecants (N25_6Fin.Alive (around U (z i)) (γ w.1 i))
            (deck 0 ∘ Ray.logPath (around U (z i)) (γ w.1 i)) x y +
          expTurn (deck 0 (Ray.logPath (around U (z i)) (γ w.1 i) x))
            (deck 0 (Ray.logPath (around U (z i)) (γ w.1 i) y)) =
        logSecants (N25_6Fin.Alive (around ⊤ (z i)) (S i w.2))
            (deck 0 ∘ Ray.logPath (around ⊤ (z i)) (S i w.2)) x y +
          expTurn (deck 0 (Ray.logPath (around ⊤ (z i)) (S i w.2) x))
            (deck 0 (Ray.logPath (around ⊤ (z i)) (S i w.2) y)) + N * (2 * π)
      rw [hls]
      simp only [e0, N29_1.logSecants_deck]
      rw [hturn x hxτ, hturn y hy, N27_5.expTurn_deck]
      ring
    have hoC : (C i).offset = -(θ i + N * (sd k).r / (sd k).σ) * (sd k).σ - ((0 : ℤ) : ℝ) * (sd k).r := rfl
    have hoB : (B i).offset = -θ i * (sd k).σ - ((0 : ℤ) : ℝ) * (sd k).r := rfl
    rw [harg, hoC, hoB, N29_11Fin.sd_σ, N29_11Fin.sd_r hk]
    have hχ : chi k ≠ 0 := (N27_5.chi_pos' hk).ne'
    field_simp
    push_cast
    ring
  choose τ hτv hτpos hτh hCp hCI hBp hBI using agree
  -- the twin in the plane gives the rule for the turned passages
  have hsτ : s < τ i₀ := hsv.trans (hτv i₀)
  have htτ : t < τ j₀ := htv.trans (hτv j₀)
  have hCA : ∀ i, C i = { A i with offset := (A i).offset + -(N * (sd k).r) } := fun i => by
    show (⟨_, _, _, -(θ i + N * (sd k).r / (sd k).σ) * (sd k).σ - ((0 : ℤ) : ℝ) * (sd k).r⟩ : Passage) =
      ⟨_, _, _, -θ i * (sd k).σ - ((0 : ℤ) : ℝ) * (sd k).r + -(N * (sd k).r)⟩
    congr 1
    field_simp
    ring
  have hpairC : (C i₀).pairedAt (C j₀) s t := by
    rw [hCA i₀, hCA j₀]; exact hpair
  have hpairB : (B i₀).pairedAt (B j₀) s t := by
    have harc : ∀ (i : Fin 2) (u : ℝ), (B i).localArc u := fun i u =>
      (hBp i).arc u (by rw [hBI i]; trivial)
    refine ⟨harc i₀ s, harc j₀ t, ?_⟩
    rw [hτpos i₀ s hsτ.le, hτpos j₀ t htτ.le]
    exact hpairC.2.2
  obtain ⟨O', H, D, p', q', r', w', hD, hfr, sr1, sr2, hL⟩ := hz4 i₀ j₀ s t hpairB
  have move : ∀ (i : Fin 2) (u : Passage) (s r : ℝ), s < τ i → N27_5.SameRead k (B i) u s r →
      N27_5.SameRead k (C i) u s r := fun i u s r hsi sr => by
    refine sameRead_congr sr (hCp i).ord (hCp i).cont
      ⟨Iio (τ i), Iio_mem_nhds hsi, fun q hq => hCI i (mem_Iic.2 (le_of_lt (mem_Iio.1 hq))), fun q hq => ?_, ?_⟩
    · exact (hτpos i q (le_of_lt hq)).symm
    · exact fun x _ y hy hxy => hτh i x y hxy (le_of_lt hy)
  have hcopy : N27_5.Copy k (fun _ => univ) H (C i₀) (C j₀) s t :=
    ⟨D, p', q', r', w', hD, hfr, move i₀ _ _ _ hsτ sr1, move j₀ _ _ _ htτ sr2, hL⟩
  have hR := meetRule_of_local (N27_5.transfer hk hpairC hcopy)
  rw [hCA i₀, hCA j₀] at hR
  exact (meetRule_shift _ _ _ _ _ _).1 hR

end Proper

end K5

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {U : Window} {m : ℂ → ℝ}

/-- **The rule and the matching at all common points of two rays of one proper field.**
`pairedAt` says that both times are interior times of local arcs and that the two points agree.
The angles are arbitrary and the two starts may coincide. -/
theorem two_ray_rule (hk : flowing k) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (hU : Greenian U)
    (hUt : U ≠ ⊤) (hc : IsConnected (points U)) (hm : Harmonic (points U) m)
    {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray} (hh : HasLawOn P h (gffLaw U m))
    (hs : ∀ i, RaySample (.proper U m) (.flow k 0 0) P (z i) (θ i) h fun x => γ x i) :
    ∀ᵐ x ∂P, ∀ s t,
      let A := Passage.ray U (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray U (z 1) (γ x 1) k (θ 1)
      A.pairedAt B s t → MeetRule k A B s t ∧ MeetRule k B A t s := by
  open IGBlueprint.Lib in
  have h27 : N28_4Fin.Frozen27_5 := N27_5Closed.n27_5
  have h28 : N28_4Fin.Frozen28_2 := N28_2Proof.n28_2
  have hPG := (N28_4Fin.graph28_3 h27 h28 hk).1
  obtain ⟨-, ⟨F, hF⟩, -⟩ := N28_4Fin.graph28_3 h27 h28 hk
  have hprob : IsProbabilityMeasure P := by
    have := N25_2.isProbabilityMeasure_gffLaw hU.2
      ((N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet)
    constructor
    have h1 := congrArg (fun μ : Measure (Fld U) => μ univ) hh.2
    simp only [Measure.map_apply_of_aemeasurable hh.1 MeasurableSet.univ, preimage_univ] at h1
    rw [h1]
    exact measure_univ
  have htwin : ∀ i, ∃ R, K5.Aligned k F (θ i) (z i) R := fun i => by
    obtain ⟨R, -, h1, h2⟩ := N28_4Fin.exists_ray_sample hk hF (θ i) (z i)
    exact ⟨R, h1, h2⟩
  choose S hS using htwin
  have hpr : ∀ i, ∀ᵐ x ∂P, IGBlueprint.Lib.N25_1Fin.Rg (N28_4Fin.sd k) (around U (z i)) (γ x i) ∧
      IGBlueprint.Lib.N28_2Fin.Fine (around U (z i)) (γ x i) ∧
      ∀ a b, N28_4Fin.Pr (N28_4Fin.cw a) (N28_4Fin.cw b) → insideCompactly (N28_4Fin.cw b) (around U (z i)) →
        N28_4Fin.lg hk hPG (N28_4Fin.cw a) (N28_4Fin.cw b) (reduceField (N28_4Fin.sd k).r
          (restrictField (N28_4Fin.cw b) (moveField (around U (z i)) (z i) (θ i * (N28_4Fin.sd k).σ) (h x)))) =
          (Ray.stop (around U (z i)) (N28_4Fin.cw a) (γ x i)).exitPath (N28_4Fin.cw a) := fun i => by
    have h1 := (hs i).2.2
    dsimp only at h1
    rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hUt)] at h1
    exact N29_11Fin.proper_sample hk hPG
      (N30_2Around.properData_around (θ i * (N28_4Fin.sd k).σ) hU hUt hc hm (hs i).1) h1
  have hall : ∀ᵐ x ∂P, ∀ a b : Fin 2 → Finset (ℕ × ℕ),
      (∀ i, N28_4Fin.Pr (N28_4Fin.cw (a i)) (N28_4Fin.cw (b i))) →
      (∀ i, insideCompactly (N28_4Fin.cw (b i)) (around U (z i))) →
      ∀ v : Fin 2 → ℝ, (∀ i, v i ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U (z i)) (γ x i)) →
        (∀ i, ∀ q ≤ v i, IGBlueprint.Lib.N25_6Fin.posAt (around U (z i)) (γ x i) q ∈ points (N28_4Fin.cw (a i))) →
        ∀ i j : Fin 2, ∀ s t, s < v i → t < v j →
          (Passage.fromRay U (z i) (γ x i) (N28_4Fin.sd k) (θ i) 0).pairedAt
            (Passage.fromRay U (z j) (γ x j) (N28_4Fin.sd k) (θ j) 0) s t →
          MeetRule k (Passage.fromRay U (z i) (γ x i) (N28_4Fin.sd k) (θ i) 0)
            (Passage.fromRay U (z j) (γ x j) (N28_4Fin.sd k) (θ j) 0) s t := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hab : (∀ i, N28_4Fin.Pr (N28_4Fin.cw (a i)) (N28_4Fin.cw (b i))) ∧
        ∀ i, insideCompactly (N28_4Fin.cw (b i)) (around U (z i))
    · exact (K5.pair_rule hk h27 h28 hF hPG hU hUt hc hm hh hs hS hpr a b hab.1 hab.2).mono
        fun _ h' _ _ => h'
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hab
  filter_upwards [hall, ae_all_iff.2 hpr] with x h1 h2
  intro s t A B hp
  have hA : ∀ i : Fin 2, ∀ u : ℝ, (Passage.fromRay U (z i) (γ x i) (N28_4Fin.sd k) (θ i) 0).localArc u →
      ∃ v, u < v ∧ v ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U (z i)) (γ x i) := fun i u hu => by
    obtain ⟨d, hd, hI, -⟩ := hu
    exact ⟨u + d, by linarith, hI ⟨by linarith, le_rfl⟩⟩
  obtain ⟨v0, hsv, hv0⟩ := hA 0 s hp.1
  obtain ⟨v1, htv, hv1⟩ := hA 1 t hp.2.1
  set v : Fin 2 → ℝ := ![v0, v1] with hvd
  have hv : ∀ i, v i ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U (z i)) (γ x i) := fun i => by
    fin_cases i
    exacts [hv0, hv1]
  have hw := fun i => K5.exists_windows (p := N28_4Fin.sd k) (h2 i).1 (h2 i).2.1 (hv i)
  choose a b hP hI hpos using hw
  have key := h1 a b hP hI v hv hpos
  exact ⟨key 0 1 s t hsv htv hp, key 1 0 t s htv hsv ⟨hp.2.1, hp.1, hp.2.2.symm⟩⟩

end IGBlueprint.PrintedIV
