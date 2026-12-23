import IGBlueprint.Lib.N11_4AwgSet
import IGBlueprint.Lib.N11_4AvgSid
import IGBlueprint.Lib.N11_4RomCht

/-!
# Node 11.4, the arrival gates: the disc of one mark, with constants which do not depend on the key

`side_uniform`: for every key the mark on the side `s` has a disc chart whose inner half disc holds the component `Wn` of the mark, whose disc keeps
off the component `Tn` of the end, and whose gate has a width, a derivative and a level bounded by constants chosen before the key. The bound of the
derivative is `thin`; those of the level are the window and Koebe's theorem.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Awg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4FrG (radius_params)
open IGBlueprint.Lib.N11_4Avg (Dsc inr aff mk mk_cl)
open IGBlueprint.Lib.N11_4Rga (Dsk Apart Serves lsph relC relC_pos relC_le uniform fin_lower fin_upper mem_ball_I zp_of_good f_eq f_im)
open IGBlueprint.Lib.N10_7Fin (Zp)
open QuantumZipper.CA.Koebe

/-- Koebe: a univalent map without zeros is not small where its derivative is large. -/
theorem koebe_low {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) (hi : InjOn f {z : ℂ | 0 < z.im})
    (h0 : ∀ z : ℂ, 0 < z.im → f z ≠ 0) {z : ℂ} (hz : 0 < z.im) : 1 / 48 * z.im * ‖deriv f z‖ ≤ ‖f z‖ := by
  have h2 := infDist_compl_image_ge hd hi hz
  have h3 : infDist (f z) (f '' {z : ℂ | 0 < z.im})ᶜ ≤ ‖f z‖ := by
    have : (0 : ℂ) ∈ (f '' {z : ℂ | 0 < z.im})ᶜ := by rintro ⟨v, hv, e⟩; exact h0 v hv e
    simpa using infDist_le_dist_of_mem (x := f z) this
  rw [koebeCovConst] at h2
  exact h2.trans h3

/-- Read towards the end, a chart has the same logarithmic derivative and the same level up to the sign. -/
theorem turn_coord (e : End) {d : ChordData} (hd : d.good) {z : ℂ} (hz : 0 < z.im) :
    ‖deriv (localCoord (e.turn ∘ d.f)) z‖ / ‖localCoord (e.turn ∘ d.f) z‖ = ‖deriv (localCoord d.f) z‖ / ‖localCoord d.f z‖ ∧
      |Real.log ‖localCoord (e.turn ∘ d.f) z‖| = |Real.log ‖localCoord d.f z‖| := by
  cases e
  · exact ⟨rfl, rfl⟩
  · have hne : ∀ w : ℂ, 0 < w.im → localCoord d.f w ≠ 0 := fun w hw h => by
      have h1 := f_im hd hw
      rw [h, zero_im] at h1
      exact lt_irrefl _ h1
    have h1 : ∀ w : ℂ, 0 < w.im → localCoord (End.top.turn ∘ d.f) w = -(localCoord d.f w)⁻¹ := fun w hw => by
      show value (exchange (d.f (pt w))) = _
      rw [f_eq hd hw, exchange_pt (hne w hw)]
      rfl
    have hopen : {w : ℂ | 0 < w.im} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_im).mem_nhds hz
    have h2 : localCoord (End.top.turn ∘ d.f) =ᶠ[𝓝 z] fun w => -(localCoord d.f w)⁻¹ := by
      filter_upwards [hopen] with w hw using h1 w hw
    have h3 : HasDerivAt (localCoord d.f) (deriv (localCoord d.f) z) z :=
      ((zp_of_good hd).diff.differentiableAt hopen).hasDerivAt
    have h4 : 0 < ‖localCoord d.f z‖ := norm_pos_iff.2 (hne z hz)
    refine ⟨?_, ?_⟩
    · have h5 : deriv (fun w => -(localCoord d.f w)⁻¹) z = -(-deriv (localCoord d.f) z / localCoord d.f z ^ 2) :=
        ((h3.inv (hne z hz)).neg).deriv
      rw [h2.deriv_eq, h5, h1 z hz, norm_neg, norm_neg, norm_div, norm_neg, norm_inv, norm_pow]
      field_simp
    · rw [h1 z hz, norm_neg, norm_inv, Real.log_inv, abs_neg]

/-- What the disc chart `L` with the radius `ρ` and the width `α` does for the mark `β` with its component `W`, against `T`. -/
structure Cap (T W : Set Sph) (a : ChordData) (β δ H : ℝ) (L : ℂ → ℂ) (ρ α : ℝ) : Prop where
  dsc : Dsc L
  mark : L 0 = β
  pos : 0 < ρ
  lt : ρ < 1
  wpos : 0 < α
  wle : α ≤ 1
  out : ρ * Real.exp (4 * Real.pi * α) < 1
  off : Disjoint T (lsph L '' ball 0 1)
  hold : ∀ p ∈ W, ∃ w : ℂ, 0 ≤ w.im ∧ ‖w‖ < inr ρ α ∧ lsph L w = p
  wide : δ ≤ α
  der : δ ≤ ‖deriv (localCoord a.f) (L (ρ * I))‖ * (‖deriv L (ρ * I)‖ * (ρ * Real.pi)) / ‖localCoord a.f (L (ρ * I))‖
  lev : |Real.log ‖localCoord a.f (L (ρ * I))‖| ≤ H

variable {J : Junction} {P Z S : Set Sph}

/-- The component of the mark at its scale, and what lies on its two sides. -/
theorem side_facts (hJ : Fit J) (hP : SeatA J P Z) (hS : HullS J Z S) {u : ℂ → ℝ} {E c₀ c₁ : ℝ} (hu : N14_1FinTrcFwd.Tfn u E)
    (hc : (c₀ - c₁) ^ 2 = 1) (h0 : ∀ p ∈ offB J Z, N9_3Fin.ext u p = c₀) (h1 : ∀ p ∈ S, N9_3Fin.ext u p = c₁) {r : Side → ℝ} {k : Key}
    {U : Set Sph} {a : ChordData} {b ℓ m : Side → ℝ} (hk : SlitA J k) (hap : ApartA J k) (hkP : KeyP J P k) (D : DomB J S k U)
    (C : ChartB J Z r k U a b ℓ m) (s : Side) : ∃ l > (0 : ℝ),
      Cmp (J.e.turn ∘ a.f) (rd J (offB J Z)) (s.sign * b s) l (Wn J Z a b s) ∧
      (∀ v w : ℂ, pt v ∈ Wn J Z a b s → pt w ∈ Tn S a → relC E * l ≤ ‖v - w‖) ∧
      Over (J.e.turn ∘ a.f) (rd J (slits J)) (s.sign * b s) l (relC E) ∧ Over (J.e.turn ∘ a.f) (rd J P) (s.sign * b s) l (relC E) := by
  have hpT := pole_T D C
  have hWp : pole ∉ Wn J Z a b s := fun h => disjoint_left.1 (T_W hS s) (mem_connectedComponentIn hpT) h
  have hβ : pt ((s.sign * b s : ℝ) : ℂ) ∈ Wn J Z a b s := mem_connectedComponentIn (mk_W C s)
  obtain ⟨v, hv, hne⟩ := exists_other hJ hP hk hap C s
  obtain ⟨n, hn, hl, hmax⟩ := farthest (W_closed hP C s) hWp hβ hv hne
  set β : ℝ := s.sign * b s with hβd
  set l := ‖n - (β : ℂ)‖ with hld
  have hdist : ∀ v w : ℂ, pt v ∈ Wn J Z a b s → pt w ∈ Tn S a → relC E * l ≤ ‖v - w‖ := fun v w hv hw =>
    N11_4Avg.rel_dist₂ (zp_of_good C.good) hu hc (K := Wn J Z a b s) (T := Tn S a) isPreconnected_connectedComponentIn
      (fun p hp => (W_sub s hp).1) (fun p hp => h0 _ (W_sub s hp).2) isPreconnected_connectedComponentIn
      (fun p hp => (T_sub hp).1) (mem_connectedComponentIn hpT) (fun p hp => h1 _ (T_sub hp).2) hβ hn hl hv hw
  have hsg : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  have hlu := (C.order s).1
  have hlm := (C.order s).2.1.trans (C.order s).2.2
  have hlW : ∀ y ∈ Icc (ℓ s) (m s), pt ((s.sign * y : ℝ) : ℂ) ∈ Wn J Z a b s := fun y hy => middle_W C s ⟨y, hy, rfl⟩
  have hx : ∀ y ∈ Icc (ℓ s) (m s), |(s.sign * y - β) / l| ≤ 1 := fun y hy => by
    rw [abs_div, abs_of_pos hl, div_le_one hl]
    have h2 := hmax _ (hlW y hy)
    rwa [← ofReal_sub, norm_real, Real.norm_eq_abs] at h2
  refine ⟨l, hl, ⟨isPreconnected_connectedComponentIn, fun p hp => (W_sub s hp).1, hβ, ⟨n, hn, rfl⟩, hmax, ?_⟩, hdist,
    ⟨(s.sign * ℓ s - β) / l, -s.sign, hx _ ⟨le_rfl, hlm⟩, by rw [abs_neg, hsg], fun t ht => ?_⟩,
    ⟨(s.sign * m s - β) / l, s.sign, hx _ ⟨hlm, le_rfl⟩, hsg, fun t ht => ?_⟩⟩
  · rintro G hG hGh ⟨p, hpG, hpW⟩ hGo
    have h2 : IsPreconnected (G ∪ Wn J Z a b s) := IsPreconnected.union p hpG hpW hG isPreconnected_connectedComponentIn
    refine subset_union_left.trans (h2.subset_connectedComponentIn (F := closure half ∩ a.f ⁻¹' offB J Z) (Or.inr hβ)
      (union_subset (fun q hq => ⟨hGh hq, ?_⟩) (W_sub s)))
    have h3 : J.e.turn (a.f q) ∈ rd J (offB J Z) := hGo ⟨q, hq, rfl⟩
    exact (mem_rd (J := J) (p := a.f q)).1 h3
  · have e : β + l * ((s.sign * ℓ s - β) / l + -s.sign * t) = s.sign * (ℓ s - l * t) := by field_simp; ring
    rw [e]
    refine mem_rd.2 (bank_slits hk C s ⟨?_, by nlinarith [ht.1]⟩)
    have h2 := hdist _ 0 (hlW _ ⟨le_rfl, hlm⟩) (zero_T hk D C)
    rw [sub_zero, norm_real, Real.norm_eq_abs, abs_mul, hsg, one_mul, abs_of_pos hlu] at h2
    nlinarith [ht.2]
  · have e : β + l * ((s.sign * m s - β) / l + s.sign * t) = s.sign * (m s + l * t) := by field_simp; ring
    rw [e]
    exact mem_rd.2 (shore_P hJ hP hkP C s (by nlinarith [ht.1]))

theorem side_uniform (hJ : Fit J) (hA : Arcs J) (hP : SeatA J P Z) (hS : HullS J Z S) (s : Side) : ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧
    ∀ (r : Side → ℝ) (k : Key) (U : Set Sph) (a : ChordData) (b ℓ m : Side → ℝ), SlitA J k → ApartA J k → KeyP J P k → DomB J S k U →
      ChartB J Z r k U a b ℓ m → ∃ L ρ α, Cap (Tn S a) (Wn J Z a b s) a (s.sign * b s) δ H L ρ α := by
  obtain ⟨u, E, c₀, c₁, hu, hc, h0, h1⟩ := R11w.Rom.sep_fn (offB_closed hP) hS.closed (offB_S hS)
  have hκ := relC_pos E
  obtain ⟨ι, hι, L, R, hL, hserve⟩ := uniform hκ
  choose ρ α hρ hρ1 ha ha1 hout hin hrρ using fun i => radius_params (hL i).2.1 (hL i).2.2.1
  set q : ι → ℂ := fun i => L i (ρ i * I) with hq
  have hqb : ∀ i, (ρ i : ℂ) * I ∈ ball (0 : ℂ) 1 := fun i => mem_ball_I (hρ i) (hρ1 i)
  have hqi : ∀ i, 0 < (q i).im := fun i => ((hL i).1.up _ (hqb i)).2 (by simpa using hρ i)
  have hdL : ∀ i, 0 < ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi) := fun i => mul_pos (norm_pos_iff.2
    (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (hL i).1.diff (hL i).1.inj (hqb i))) (mul_pos (hρ i) Real.pi_pos)
  obtain ⟨m1, hm1, hm1'⟩ := fin_lower (fun i => (q i).im) hqi
  obtain ⟨m2, hm2, hm2'⟩ := fin_lower _ hdL
  obtain ⟨m3, hm3, hm3'⟩ := fin_lower α ha
  obtain ⟨M, hM1, hM⟩ := fin_upper fun i => ‖q i‖
  obtain ⟨η, hη, htri⟩ := tri_exists hJ hA hP
  obtain ⟨ε, hε, hthin⟩ := thin (κ := relC E) (R := M) hη hκ (by linarith [relC_le hu.nonneg]) hm1
  have hlam : 0 < 1 / 48 * m1 * ε := by positivity
  have hL0 := hJ.pos
  refine ⟨min m3 (ε * m2 / Real.exp (12 * J.L)), 12 * J.L + |Real.log (1 / 48 * m1 * ε)| + 1, lt_min hm3 (by positivity),
    by positivity, fun r k U a b ℓ m hk hap hkP D C => ?_⟩
  obtain ⟨l, hl, hW, hdist, hOA, hOB⟩ := side_facts hJ hP hS hu hc h0 h1 hk hap hkP D C s
  have hWp : pole ∉ Wn J Z a b s := fun h => disjoint_left.1 (T_W hS s) (mem_connectedComponentIn (pole_T D C)) h
  obtain ⟨T', W', hAp, hser⟩ := scale isPreconnected_connectedComponentIn (mem_connectedComponentIn (pole_T D C)) (zero_T hk D C)
    (fun p hp => (T_sub hp).1) hW.conn hW.up hWp hl hW.mark hW.size hdist
  obtain ⟨i, hi⟩ := hserve _ _ hAp
  obtain ⟨hoff, hhold⟩ := hser _ _ hi
  set β : ℝ := s.sign * b s with hβ
  set c : ℂ := (β : ℂ) + (l : ℂ) * q i with hcd
  have hci : c.im = l * (q i).im := by rw [hcd, add_im, ofReal_im, zero_add, im_ofReal_mul]
  have hc0 : 0 < c.im := by rw [hci]; exact mul_pos hl (hqi i)
  have hz : Zp (J.e.turn ∘ a.f) := R11w.Rom.zp_turn J.e (zp_of_good C.good)
  set Ψ := J.e.turn ∘ a.f with hΨ
  have hΨi : 0 < (localCoord Ψ c).im := R11w.Rom.coord_maps hz hc0
  have hup : ‖localCoord Ψ c‖ ≤ Real.exp (12 * J.L) := by
    have h2 : a.f (pt c) ∈ Win J := (f_win D C ⟨c, hc0, rfl⟩).2
    have h3 : J.e.turn (pt (localCoord Ψ c)) ∈ J.e.near (-(12 * J.L)) := by
      rw [← hz.pt_eq hc0]
      show J.e.turn (J.e.turn (a.f (pt c))) ∈ _
      rw [turn_turn]; exact h2
    exact (N11_4Avg.turn_near.1 h3).le
  have hthin' : ε ≤ ‖deriv (localCoord Ψ) c‖ * l :=
    hthin Ψ hz _ _ _ _ β l (q i) hl (hm1' i) (hM i) (htri _ hΨi.le hup) hOA hOB hW
  have hinj : InjOn (localCoord Ψ) {z : ℂ | 0 < z.im} := fun z hz' w hw e => by
    have h1 : Ψ (pt z) = Ψ (pt w) := by rw [hz.pt_eq hz', hz.pt_eq hw, e]
    exact OnePoint.coe_injective (hz.injh ⟨z, hz', rfl⟩ ⟨w, hw, rfl⟩ h1)
  have hlow : 1 / 48 * m1 * ε ≤ ‖localCoord Ψ c‖ := by
    refine le_trans ?_ (koebe_low hz.diff hinj (fun w hw e => ?_) hc0)
    · rw [hci]
      have h3 : 1 / 48 * m1 * ε ≤ 1 / 48 * (q i).im * (‖deriv (localCoord Ψ) c‖ * l) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hm1' i) (by norm_num)) hthin' hε.le (mul_nonneg (by norm_num) (hqi i).le)
      exact h3.trans_eq (by ring)
    · have h2 : 0 < (localCoord Ψ w).im := R11w.Rom.coord_maps hz hw
      rw [e, zero_im] at h2
      exact lt_irrefl _ h2
  have hpos : 0 < ‖localCoord Ψ c‖ := hlam.trans_le hlow
  obtain ⟨hr1, hr2⟩ := turn_coord J.e C.good hc0
  refine ⟨aff β l (L i), ρ i, α i, ⟨Dsc.of_dsk (hL i).1 hl _, ?_, hρ i, hρ1 i, ha i, ha1 i, hout i, hoff,
    fun p hp => ?_, (min_le_left _ _).trans (hm3' i), ?_, ?_⟩⟩
  · show (β : ℂ) + (l : ℂ) * L i 0 = _
    rw [(hL i).1.zero, mul_zero, add_zero]
  · obtain ⟨w, hw, e⟩ := hhold p hp
    exact ⟨w, hw.1, hw.2.trans_lt (hin i), e⟩
  · refine (min_le_right _ _).trans ?_
    have e1 : deriv (aff β l (L i)) (ρ i * I) = l * deriv (L i) (ρ i * I) :=
      ((((hL i).1.diff.differentiableAt (isOpen_ball.mem_nhds (hqb i))).hasDerivAt.const_mul _).const_add _).deriv
    rw [e1, norm_mul, norm_real, Real.norm_of_nonneg hl.le]
    show _ ≤ ‖deriv (localCoord a.f) c‖ * (l * ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) / ‖localCoord a.f c‖
    have e2 : ‖deriv (localCoord a.f) c‖ * (l * ‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) / ‖localCoord a.f c‖ =
        ‖deriv (localCoord Ψ) c‖ * l * (‖deriv (L i) (ρ i * I)‖ * (ρ i * Real.pi)) / ‖localCoord Ψ c‖ := by
      rw [mul_div_right_comm, ← hr1]; ring
    rw [e2]
    exact div_le_div₀ (mul_nonneg (by positivity) (hdL i).le) (mul_le_mul hthin' (hm2' i) hm2.le (by positivity)) hpos hup
  · show |Real.log ‖localCoord a.f c‖| ≤ _
    rw [← hr2]
    have l1 := Real.log_le_log hpos hup
    have l2 := Real.log_le_log hlam hlow
    rw [Real.log_exp] at l1
    have l3 := neg_abs_le (Real.log (1 / 48 * m1 * ε))
    have l4 := abs_nonneg (Real.log (1 / 48 * m1 * ε))
    exact abs_le.2 ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N11_4Awg
