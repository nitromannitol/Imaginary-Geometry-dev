import IGBlueprint.Lib.N78_MyfRay
import IGBlueprint.Lib.N79_1RulRaiRun

/-!
# Node 78.1, `HeldSideStep`: a side chart of the held path in the chart of a region

`f` is a chart of the side `e` of the held path, `D` a chamber or a pocket which contains `deck k ∘ f`, and `τ` a turn of `D` which fits the secants.
`side_core`: the shift `k` is that of the lift on the ray `e.opp` of `D`, the change of charts `ψ` is real on the segment with values on this ray, and the
argument `a` of `f'` is `τ ∘ ψ` up to a term which tends to 0.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myf

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mue
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (inv inv_spec inv_diff)
open IGBlueprint.Lib.N79_1Rul (rail Fits)
open IGBlueprint.Lib.N79_1Rul.Rai (copy rail_eq Bank Fit half_mono deck_neg deck_sub)
open IGBlueprint.Lib.N27_6Fin (mem_clHalf clHalf_sub)

variable {I : AnnularCut} {X : DirectedPair} {D : Chamber} {r : ℝ}

/-- The gap beside a path has no point of a lift of the path. -/
theorem gap_out (hI : I.marked) (o : I.ordered X) (j second : Bool) {z : ℂ} (hz : z ∈ I.gap (pr X j) second) (k : ℤ) :
    z ∉ range (deck k ∘ ext (pr X j)) := by
  obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
  have b1 := Below.deck R.one.proper R.two.proper R.low 1
  obtain ⟨pa, hs⟩ : ProperLine (ext (pr X j)) ∧ Below (ext (pr X j)) (deck 1 ∘ ext (pr X j)) := by
    cases j; exacts [⟨R.one.proper, R.low.trans R.high⟩, ⟨R.two.proper, R.high.trans b1⟩]
  cases second
  · have hz : z ∈ upSet (deck (-1) ∘ ext (pr X j)) ∩ downSet (ext (pr X j)) := hz
    have e : deck 1 ∘ (deck (-1) ∘ ext (pr X j)) = ext (pr X j) := by rw [deck_comp, show (1 : ℤ) + -1 = 0 by norm_num, dk0]
    have h1 : Below (deck (-1) ∘ ext (pr X j)) (deck 1 ∘ (deck (-1) ∘ ext (pr X j))) := by
      have := Below.deck pa (N29_2.properLine_deck pa 1) hs (-1)
      rw [e]; rwa [deck_comp, show (-1 : ℤ) + 1 = 0 by norm_num, dk0] at this
    have := N79_1Rul.Nea.gap_free (N29_2.properLine_deck pa (-1)) h1 (z := z) (by rw [e]; exact hz) (k + 1)
    rwa [deck_comp, show k + 1 + -1 = k by ring] at this
  · exact N79_1Rul.Nea.gap_free pa hs (show z ∈ upSet (ext (pr X j)) ∩ downSet (deck 1 ∘ ext (pr X j)) from hz) k

/-- The points of the closed half plane off the open one. -/
theorem edge_half {h : Sph} (hh : h ∈ closure half) (hn : h ∉ half) : h = pole ∨ ∃ x : ℝ, h = realPt x := by
  by_cases h0 : h = pole
  · exact Or.inl h0
  obtain ⟨w, rfl⟩ := N79_1RulHld.exists_pt h0
  have h1 : 0 ≤ w.im := by
    have h2 : w ∈ closure H := N79_1RulHld.closure_pt.1 hh
    rwa [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0] at h2
  have h2 : w.im = 0 := le_antisymm (not_lt.1 fun h => hn ⟨w, h, rfl⟩) h1
  exact Or.inr ⟨w.re, congrArg pt (Complex.ext rfl (by rw [Complex.ofReal_im]; exact h2))⟩

theorem real_cl (hr : 0 < r) {x : ℝ} (hx : x ∈ Icc (-r) r) : ((x : ℝ) : ℂ) ∈ closure (halfDisk r) := by
  have h1 : ContinuousOn (fun x : ℝ => (x : ℂ)) (closure (Ioo (-r) r)) := Complex.continuous_ofReal.continuousOn
  have h2 := h1.image_closure ⟨x, by rwa [closure_Ioo (by linarith)], rfl⟩
  refine closure_minimal ?_ isClosed_closure h2
  rintro _ ⟨y, hy, rfl⟩
  exact mem_clHalf (by simp) (by simpa using abs_lt.2 hy)

/-- The points on the side of a ray. -/
def flank (e : Side) : Set Sph := pt '' {z : ℂ | 0 < e.sign * z.re}

theorem flank_open (e : Side) : IsOpen (flank e) :=
  pt_emb.isOpenMap _ (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))

theorem flank_real {e : Side} {ξ : ℝ} : realPt ξ ∈ flank e ↔ ξ ∈ e.ray := by
  constructor
  · rintro ⟨z, hz, h⟩
    have : z = (ξ : ℂ) := pt_emb.injective h
    rw [this] at hz; exact hz
  · intro h; exact ⟨(ξ : ℂ), h, rfl⟩

theorem flank_pole {e : Side} : pole ∉ flank e := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h

/-- Beside a place on a ray there is a segment of places on the ray. -/
theorem spread (hr : 0 < r) {q : ℝ → Sph} (qc : ContinuousOn q (Icc (-r) r)) (hq : ∀ x ∈ Icc (-r) r, q x = pole ∨ ∃ ξ : ℝ, q x = realPt ξ) {e : Side}
    {x : ℝ} (hx : x ∈ Icc (-r) r) {ξ : ℝ} (hξ : ξ ∈ e.ray) (h : q x = realPt ξ) :
    ∃ a b, a < b ∧ Icc a b ⊆ Icc (-r) r ∧ ∀ y ∈ Icc a b, ∃ η ∈ e.ray, q y = realPt η := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 ((qc x hx) ((flank_open e).mem_nhds (h ▸ flank_real.2 hξ)))
  have hs : Icc (max (-r) (x - δ / 2)) (min r (x + δ / 2)) ⊆ Icc (-r) r := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  refine ⟨_, _, max_lt (lt_min (by linarith) (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith)), hs, fun y hy => ?_⟩
  have h1 : q y ∈ flank e := hb ⟨by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right _ _).trans hy.1], by linarith [hy.2.trans (min_le_right _ _)]⟩, hs hy⟩
  rcases hq y (hs hy) with h2 | ⟨η, h2⟩
  · rw [h2] at h1; exact absurd h1 flank_pole
  · exact ⟨η, flank_real.1 (h2 ▸ h1), h2⟩

theorem copy_inj {second : Bool} {e e' : Side} (h : copy second e = copy second e') : e = e' := by
  cases second <;> cases e <;> cases e' <;> first | rfl | (simp [copy, Side.select] at h)

theorem ray_cases {ξ : ℝ} (h : ξ ≠ 0) (e : Side) : ξ ∈ e.ray ∨ ξ ∈ e.opp.ray := by
  have k : ξ ∈ Side.left.ray ∨ ξ ∈ Side.right.ray := by
    rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl (by show 0 < (-1 : ℝ) * ξ; linarith)
    · exact Or.inr (by show 0 < (1 : ℝ) * ξ; linarith)
  cases e; exacts [k, k.symm]

theorem lift_shift {F : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {U : Set ℂ} (h : PairLift U F T) (n : ℤ) : PairLift U (fun w => deck n (F w)) T := by
  refine ⟨h.1, fun z hz w hw hne => ?_⟩
  rw [deck_sub]; exact h.2 z hz w hw hne

/-- What `side_core` gives. -/
structure Core (I : AnnularCut) (D : Chamber) (second : Bool) (e : Side) (r : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) (k : ℤ) (τ : ℂ → ℝ) (ρ : ℝ) (ψ : ℂ → ℂ) : Prop where
  shift : k = copy second e.opp
  le : ρ ≤ r
  up : Up ρ ψ
  read : ∀ z ∈ closure (halfDisk ρ), D.chart (pt (ψ z)) = pt (deck k (f z))
  ray : ∀ x ∈ Icc (-ρ) ρ, (ψ (x : ℝ)).re ∈ e.opp.ray
  turn : Tendsto (fun z => a z - τ (ψ z)) (𝓝[H] (0 : ℂ)) (𝓝 0)

/-- **The side of the held path in the chart of a region.** -/
theorem side_core (hI : I.marked) (o : I.ordered X) {j : Bool} (hb : NoBank (pr X j)) {second : Bool} (hD : D.marked)
    (hg : D.U ⊆ pt '' I.gap (pr X j) second) {e : Side} {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ} (B : Bank I (pr X j) e 0 1 r f)
    (Ft : Fit I (pr X j) e r f T a) {k : ℤ} (hk : ∀ z ∈ halfDisk r, pt (deck k (f z)) ∈ D.U) {E : Finset ℝ}
    (hW : ∀ e' : Side, ∀ ξ ∈ e'.ray, ξ ∉ E → ∃ z, D.chart (realPt ξ) = pt z ∧
      (z ∈ range (rail I (pr X j) second e') ∨ z.re = 0 ∨ z.re = I.modulus))
    {T' : ℂ → ℂ → ℝ} {τ : ℂ → ℝ} (hF : Fits I (pr X j) second D T' τ) : ∃ ρ ψ, Core I D second e r f a k τ ρ ψ := by
  have hr := B.1
  obtain ⟨-, fc, fi, fd, -, ft, fo⟩ := B
  set A := pr X j with hA
  obtain ⟨M', Y, P⟩ : ∃ M' Y, Arm A M' I.modulus Y := by
    obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o; rw [hA]; cases j; exacts [⟨_, _, R.one⟩, ⟨_, _, R.two⟩]
  have hsub : ∀ x ∈ Icc (-r) r, ((x : ℝ) : ℂ) ∈ closure (halfDisk r) := fun x hx => by
    exact real_cl hr hx
  have rc : Continuous fun x : ℝ => (x : ℂ) := Complex.continuous_ofReal
  have ri : Function.Injective fun x : ℝ => (x : ℂ) := Complex.ofReal_injective
  set g : ℂ → ℂ := fun z => deck k (f z) with hgd
  have gc : ContinuousOn g (closure (halfDisk r)) := (dk_cont k).comp_continuousOn fc
  have gi : InjOn g (closure (halfDisk r)) := fun x hx y hy h => fi hx hy (dk_inj k h)
  have gd : DifferentiableOn ℂ g (halfDisk r) := fd.add_const _
  obtain ⟨p1, p2, p3⟩ := plc_facts hD gc gi hk
  have hcc := (N79_1Rul.chart_strip hD).1.1.1
  have in_half : ∀ x ∈ closure half, D.chart x ∈ D.U → x ∈ half := fun x hx h => by
    obtain ⟨y, hy, e1⟩ := hcc.2.2.1.surjOn h
    rwa [← N79_1Rul.chart_inj hD (subset_closure hy) hx e1]
  -- the times
  have ft' := ft
  choose! t ht hft using ft'
  have hfe : ∀ x ∈ Icc (-r) r, f (x : ℝ) = ext A (t x) := fun x hx => by rw [hft x hx, Arm.ext_mid (Ioo_subset_Icc_self (ht x hx))]
  let q : ℝ → Sph := fun x => plc D g (x : ℂ)
  have qc : ContinuousOn q (Icc (-r) r) := p2.comp rc.continuousOn hsub
  have qi : InjOn q (Icc (-r) r) := fun x hx y hy h => ri (p3 (hsub x hx) (hsub y hy) h)
  have qv : ∀ x ∈ Icc (-r) r, D.chart (q x) = pt (deck k (f (x : ℝ))) := fun x hx => (p1 _ (hsub x hx)).2
  have qr : ∀ x ∈ Icc (-r) r, q x = pole ∨ ∃ ξ : ℝ, q x = realPt ξ := fun x hx => by
    refine edge_half (p1 _ (hsub x hx)).1 fun h => ?_
    have h1 : D.chart (q x) ∈ D.U := hcc.2.2.1.mapsTo h
    rw [qv x hx] at h1
    obtain ⟨w, hw, e1⟩ := hg h1
    rw [pt_emb.injective e1, hfe x hx] at hw
    exact gap_out hI o j second hw k ⟨t x, rfl⟩
  have key : ∀ {e' : Side} {x ξ : ℝ}, x ∈ Icc (-r) r → ξ ∈ e'.ray → q x = realPt ξ → k = copy second e' := fun {e' x ξ} hx hξ h => by
    obtain ⟨c, d, hcd, hs, h1⟩ := spread hr qc qr hx hξ h
    exact one_ray hI o hb (f := fun x : ℝ => f x) (fc.comp rc.continuousOn hsub) (fun x hx y hy h => ri (fi (hsub x hx) (hsub y hy) h)) ft qi qv
      (hW e') hcd hs h1
  -- the ray
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : Side, k = copy second e₀ := by
    have h1 : (q '' Ioo (-r) r).Infinite := (Ioo_infinite (by linarith)).image (qi.mono Ioo_subset_Icc_self)
    obtain ⟨_, ⟨⟨x, hx, rfl⟩, h2⟩⟩ := (h1.sdiff (toFinite {pole, realPt 0})).nonempty
    have hx' := Ioo_subset_Icc_self hx
    rcases qr x hx' with h | ⟨ξ, h⟩
    · exact absurd (Or.inl h) h2
    · have h0 : ξ ≠ 0 := fun h' => h2 (Or.inr (by rw [h, h']; rfl))
      rcases ray_cases h0 .left with h' | h'
      exacts [⟨_, key hx' h' h⟩, ⟨_, key hx' h' h⟩]
  have qs : ∀ x ∈ Icc (-r) r, q x = pole ∨ q x = realPt 0 ∨ ∃ ξ ∈ e₀.ray, q x = realPt ξ := fun x hx => by
    rcases qr x hx with h | ⟨ξ, h⟩
    · exact Or.inl h
    right
    by_cases h0 : ξ = 0
    · left; rw [h, h0]
    · right
      rcases ray_cases h0 e₀ with h' | h'
      · exact ⟨ξ, h', h⟩
      · have := copy_inj (he₀.symm.trans (key hx h' h))
        cases e₀ <;> simp [Side.opp] at this
  -- order and secants on the ray
  have ord : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, ∀ ξ ∈ e₀.ray, ∀ η ∈ e₀.ray, q x = realPt ξ → q y = realPt η → |ξ| < |η| →
      t x < t y ∧ logSecants univ (ext A) (t x) (t y) = T' ξ η + e₀.select π 0 := fun x hx y hy ξ hξ η hη h1 h2 h3 => by
    have on : ∀ x ∈ Icc (-r) r, ∀ ξ : ℝ, q x = realPt ξ → D.chart (realPt ξ) = pt (rail I A second e₀ (t x)) := fun x hx ξ h => by
      rw [← h, qv x hx, hfe x hx, rail_eq, he₀]; rfl
    have := hF.2.2 e₀ ξ hξ η hη h3 (t x) (ht x hx) (t y) (ht y hy) (on x hx ξ h1) (on y hy η h2)
    rwa [rail_eq, N29_1.logSecants_deck] at this
  have mon : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, x < y → e.select (t x < t y) (t y < t x) := fun x hx y hy h =>
    fo x hx y hy h _ (ht x hx) _ (ht y hy) (hft x hx) (hft y hy)
  obtain ⟨ξ₀, hξ₀, hq0⟩ := seat_zero hr qc qi qs (t := t) (by
    cases e
    · exact Or.inl fun x hx y hy h => mon x hx y hy h
    · exact Or.inr fun x hx y hy h => mon x hx y hy h) fun x hx y hy ξ hξ η hη h1 h2 h3 => (ord x hx y hy ξ hξ η hη h1 h2 h3).1
  -- a smaller half disk
  have h0c : (0 : ℂ) ∈ closure (halfDisk r) := by have := hsub 0 ⟨by linarith, hr.le⟩; simpa using this
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((p2 0 h0c) ((flank_open e₀).mem_nhds (by
    have : plc D g 0 = realPt ξ₀ := by have := hq0; simpa [q] using this
    rw [this]; exact flank_real.2 hξ₀)))
  set r' := min (δ / 2) r with hr'
  have r0 : 0 < r' := lt_min (by linarith) hr
  have rr : r' ≤ r := min_le_right _ _
  have cs : closure (halfDisk r') ⊆ closure (halfDisk r) := closure_mono (half_mono rr)
  have is : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) rr
  have fl : ∀ z ∈ closure (halfDisk r'), plc D g z ∈ flank e₀ := fun z hz => hball ⟨by
    rw [mem_ball_zero_iff]; exact ((clHalf_sub hz).2.trans (min_le_left _ _)).trans_lt (by linarith), cs hz⟩
  set ψ : ℂ → ℂ := fun z => value (plc D g z) with hψ
  have pv : ∀ z ∈ closure (halfDisk r'), plc D g z = pt (ψ z) := fun z hz => by
    obtain ⟨w, -, h⟩ := fl z hz
    simp only [hψ]; rw [← h]; rfl
  have hreal : ∀ x ∈ Icc (-r') r', ∃ ξ ∈ e₀.ray, q x = realPt ξ ∧ ψ ((x : ℝ) : ℂ) = ξ := fun x hx => by
    have hx1 : ((x : ℝ) : ℂ) ∈ closure (halfDisk r') := by
      exact real_cl r0 hx
    have h1 : q x ∈ flank e₀ := fl _ hx1
    rcases qr x (is hx) with h | ⟨ξ, h⟩
    · rw [h] at h1; exact absurd h1 flank_pole
    · exact ⟨ξ, flank_real.1 (h ▸ h1), h, pt_emb.injective ((pv _ hx1).symm.trans h)⟩
  have hBU : pt '' (pt ⁻¹' D.U) = D.U := image_preimage_eq_of_subset fun x hx => by obtain ⟨w, -, rfl⟩ := hg hx; exact ⟨w, rfl⟩
  have hCh : ChordChart D.chart (pt '' (pt ⁻¹' D.U)) D.enter D.leave := by rw [hBU]; exact (N79_1Rul.chart_strip hD).1
  have ψH : ∀ z ∈ halfDisk r', ψ z ∈ H := fun z hz => by
    have h1 := p1 z (cs (subset_closure hz))
    have h2 := in_half _ h1.1 (by rw [h1.2]; exact hk z (half_mono rr hz))
    rw [pv z (subset_closure hz)] at h2
    obtain ⟨w, hw, e1⟩ := h2
    rwa [← pt_emb.injective e1]
  have hUp : Up r' ψ := by
    refine ⟨r0, fun z hz => ?_, ?_, fun z hz w hw h => ?_, ψH, fun x hx => ?_⟩
    · refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ ((p2 z (cs hz)).mono cs)
      rw [pv z hz]; exact N74_1Full.continuousAt_value' _
    · have h1 : DifferentiableOn ℂ (fun z => inv D.chart (g z)) (halfDisk r') :=
        (inv_diff hCh).comp (gd.mono (half_mono rr)) fun z hz => hk z (half_mono rr hz)
      refine h1.congr fun z hz => ?_
      obtain ⟨h2, h3⟩ := inv_spec hCh (show g z ∈ pt ⁻¹' D.U from hk z (half_mono rr hz))
      refine N79_1PosSta.chart_inj hCh (ψH z hz) h2 (Eq.trans ?_ h3.symm)
      show value (D.chart (pt (ψ z))) = g z
      rw [← pv z (subset_closure hz), (p1 z (cs (subset_closure hz))).2]; rfl
    · exact p3 (cs (subset_closure hz)) (cs (subset_closure hw)) (by rw [pv z (subset_closure hz), pv w (subset_closure hw)]; exact congrArg pt h)
    · obtain ⟨ξ, -, -, h⟩ := hreal x hx; rw [h]; simp
  -- the orientation
  have h0m : (0 : ℝ) ∈ Icc (-r') r' := ⟨by linarith, r0.le⟩
  have hop : e₀ = e.opp := by
    have hm : r' / 2 ∈ Icc (-r') r' := ⟨by linarith, by linarith⟩
    obtain ⟨ξ, hξ, h1, h2⟩ := hreal 0 h0m
    obtain ⟨η, hη, h3, h4⟩ := hreal _ hm
    have h5 := hUp.mono (show (0 : ℝ) ∈ Ioo (-r') r' from ⟨by linarith, r0⟩) (show r' / 2 ∈ Ioo (-r') r' from ⟨by linarith, by linarith⟩) (by linarith)
    simp only [h2, h4, Complex.ofReal_re] at h5
    have h6 := mon 0 (is h0m) _ (is hm) (by linarith)
    cases e₀
    · have a1 : 0 < (-1 : ℝ) * ξ := hξ
      have a2 : 0 < (-1 : ℝ) * η := hη
      have h7 := (ord _ (is hm) 0 (is h0m) η hη ξ hξ h3 h1 (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)).1
      cases e
      · exact absurd h6 h7.not_gt
      · rfl
    · have a1 : 0 < (1 : ℝ) * ξ := hξ
      have a2 : 0 < (1 : ℝ) * η := hη
      have h7 := (ord 0 (is h0m) _ (is hm) ξ hξ η hη h1 h3 (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)).1
      cases e
      · rfl
      · exact absurd h6 h7.not_gt
  subst hop
  set ρ := r' / 2 with hρ
  have ρ0 : 0 < ρ := by linarith
  have ρr : ρ ≤ r' := by linarith
  have cs' : closure (halfDisk ρ) ⊆ closure (halfDisk r') := closure_mono (half_mono ρr)
  have is' : Icc (-ρ) ρ ⊆ Icc (-r') r' := Icc_subset_Icc (by linarith) ρr
  have hUp' : Up ρ ψ := ⟨ρ0, hUp.cont.mono cs', hUp.diff.mono (half_mono ρr), hUp.inj.mono (half_mono ρr), hUp.maps.mono_left (half_mono ρr),
    fun x hx => hUp.real x (is' hx)⟩
  have rd : ∀ z ∈ closure (halfDisk r'), D.chart (pt (ψ z)) = pt (deck k (f z)) := fun z hz => by rw [← pv z hz]; exact (p1 z (cs hz)).2
  refine ⟨ρ, ψ, he₀, ρr.trans rr, hUp', fun z hz => rd z (cs' hz), fun x hx => ?_, ?_⟩
  · obtain ⟨ξ, hξ, -, h⟩ := hreal x (is' hx); rw [h, Complex.ofReal_re]; exact hξ
  have Ft' := Ft.shrink (ρr.trans rr)
  refine turn_change (F := fun w => deck (-k) (localCoord D.chart w)) (S := T') (T := T) (σ := fun x => (ψ (x : ℝ)).re) ρ0 hUp'.cont hUp'.diff hUp'.inj hUp'.maps
    (fun x hx => hUp'.at_real hx) (hUp.mono.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (fun z hz => ?_) Ft'.1 (lift_shift hF.1 _) Ft'.2.1
    (fun z hz => ?_) fun x hx y hy hxy => ?_
  · show f z = deck (-k) (value (D.chart (pt (ψ z))))
    rw [rd z (cs' hz)]; exact (deck_neg k _).symm
  · refine (hF.2.1 z hz).comp (f := fun w : ℂ => (z, w)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_const.prodMk continuous_id).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using fun h => hw h.symm
  · obtain ⟨ξ, hξ, h1, h2⟩ := hreal x (is' hx)
    obtain ⟨η, hη, h3, h4⟩ := hreal y (is' hy)
    have h5 := hUp.mono (show x ∈ Ioo (-r') r' from ⟨by linarith [hx.1], by linarith [hx.2]⟩) (show y ∈ Ioo (-r') r' from ⟨by linarith [hy.1], by linarith [hy.2]⟩) hxy
    simp only [h2, h4, Complex.ofReal_re] at h5 ⊢
    have hx' := is (is' hx)
    have hy' := is (is' hy)
    have cl : ∀ x ∈ Icc (-r) r, ((x : ℝ) : ℂ) ∈ closure (halfDisk r) := hsub
    have rl : ∀ y : ℝ, (y : ℂ) ∈ closure H := fun y => by
      rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp
    cases e
    · have a1 : 0 < (1 : ℝ) * ξ := hξ
      have a2 : 0 < (1 : ℝ) * η := hη
      obtain ⟨h7, h8⟩ := ord x hx' y hy' ξ hξ η hη h1 h3 (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
      have h9 := Ft.2.2 x hx' y hy' _ (ht x hx') _ (ht y hy') (hft x hx') (hft y hy') h7
      have h10 : logSecants univ (ext A) (t x) (t y) = T (x : ℝ) (y : ℝ) + 0 := h9
      have h11 : logSecants univ (ext A) (t x) (t y) = T' ξ η + 0 := h8
      linarith
    · have a1 : 0 < (-1 : ℝ) * ξ := hξ
      have a2 : 0 < (-1 : ℝ) * η := hη
      obtain ⟨h7, h8⟩ := ord y hy' x hx' η hη ξ hξ h3 h1 (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)
      have h9 := Ft.2.2 y hy' x hx' _ (ht y hy') _ (ht x hx') (hft y hy') (hft x hx') h7
      have h10 : logSecants univ (ext A) (t y) (t x) = T (y : ℝ) (x : ℝ) + π := h9
      have h11 : logSecants univ (ext A) (t y) (t x) = T' η ξ + π := h8
      have s1 := (Ft.1.2 _ (hsub x hx') _ (hsub y hy') (fun h => hxy.ne (ri h))).2
      have s2 := (hF.1.2 _ (rl ξ) _ (rl η) (fun h => h5.ne (ri h))).2
      linarith

end IGBlueprint.Lib.N78_Myf
