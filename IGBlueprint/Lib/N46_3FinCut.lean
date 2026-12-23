import IGBlueprint.Lib.N44_3Fin
import IGBlueprint.Lib.N48_3FinEnd
import IGBlueprint.Lib.N43_3FinMeaB
import IGBlueprint.Lib.N48_4FinOcc
import IGBlueprint.Lib.N42_4FinChd

/-!
# Node 46.3: the cuts of the chord of a gap

`Cut c`: the curve `c` fills the closed half-plane from `0` to the pole, visits its ends once, and between any two times there is a time
`t` at which the past and the future are the closures of two disjoint Jordan discs of the half-plane (`Vis`). `cut_ae`: the chord of a gap
has these cuts, from 44.3 for the word of the gap and for its complement. `once_ae`: a fixed point is visited once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- An open set which is the image of a disc, up to the boundary. -/
def Jd (P : Region) : Prop := IsOpen P ∧ ∃ g : ℂ → Sph, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧ g '' ball 0 1 = P ∧
  g '' closedBall 0 1 = closure P

/-- A visit at the time `t`, with the open past `P` and the open future `F`. -/
structure Vis (c : Curve) (t : ℝ) (y : ℂ) (P F : Region) : Prop where
  inH : y ∈ H
  time : c.times (pt y) = {t}
  pj : Jd P
  fj : Jd F
  ph : P ⊆ half
  fh : F ⊆ half
  past : c.run '' Icc 0 t = closure P
  fut : c.run '' Icc t 1 = closure F
  dis : Disjoint P F

/-- The curve has cuts at a dense set of times. -/
structure Cut (c : Curve) : Prop where
  start : c.start = pt 0
  finish : c.finish = pole
  full : c.trace = closure half
  zero : c.times (pt 0) = {0}
  one : c.times pole = {1}
  vis : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, ∃ y P F, Vis c t y P F

theorem exch_inj : Function.Injective exchange := fun x y e => by rw [← N3_2.exchange_exchange x, e, N3_2.exchange_exchange]

theorem first_of_times {c : Curve} {x : Sph} {t : ℝ} (h : c.times x = {t}) : c.firstTime {x} = t := by
  have h1 : {s ∈ unitInterval | c.run s ∈ ({x} : Set Sph)} = {t} := h
  have h2 : t ∈ c.times x := h ▸ mem_singleton t
  unfold Curve.firstTime
  rw [h1, csInf_pair]
  exact min_eq_right h2.1.2

theorem ball_cl : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero

theorem jd_of {P : Region} (h : JordanDisk P) : Jd P := by
  obtain ⟨f, ⟨⟨-, hP, hb, -, -⟩, hc⟩, hi⟩ := h
  have hcl : closure disc = pt '' closedBall 0 1 := by
    rw [show disc = pt '' ball 0 1 from rfl, ← ball_cl]
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) (image_closure_subset_closure_image OnePoint.continuous_coe)
    rw [ball_cl]
    exact ((isCompact_closedBall 0 1).image OnePoint.continuous_coe).isClosed
  have hg : ContinuousOn (f ∘ pt) (closedBall 0 1) := hc.comp OnePoint.continuous_coe.continuousOn fun z hz => hcl ▸ mem_image_of_mem _ hz
  have h1 : (f ∘ pt) '' ball 0 1 = P := by rw [image_comp]; exact hb.image_eq
  refine ⟨hP.1, f ∘ pt, hg, fun x hx y hy e => ?_, h1, ?_⟩
  · exact OnePoint.coe_injective (hi (hcl ▸ mem_image_of_mem _ hx) (hcl ▸ mem_image_of_mem _ hy) e)
  · refine Subset.antisymm ?_ (closure_minimal ?_ ((isCompact_closedBall 0 1).image_of_continuousOn hg).isClosed)
    · rw [← h1, ← ball_cl]; exact ContinuousOn.image_closure (ball_cl.symm ▸ hg)
    · rw [← h1]; exact image_mono ball_subset_closedBall

theorem cl_exch (P : Region) : closure (exchange '' P) = exchange '' closure P := by
  have hc : Continuous exchange := N17_2Rev.continuous_exchange
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) ((isClosed_closure.isCompact.image hc).isClosed))
    (image_closure_subset_closure_image hc)

theorem im_exch (P : Region) : exchange '' P = exchange ⁻¹' P := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [mem_preimage, N3_2.exchange_exchange]
  · exact fun h => ⟨exchange x, h, N3_2.exchange_exchange x⟩

theorem jd_exch {P : Region} (h : Jd P) : Jd (exchange '' P) := by
  have hc : Continuous exchange := N17_2Rev.continuous_exchange
  obtain ⟨h1, g, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [im_exch]; exact h1.preimage hc, exchange ∘ g, hc.comp_continuousOn h2, fun x hx y hy e => h3 hx hy (exch_inj e), ?_, ?_⟩
  · rw [image_comp, h4]
  · rw [image_comp, h5, cl_exch]

/-- What 44.3 says at a point. -/
def Arm (c : Curve) (y : ℂ) : Prop := ∃ (t : ℝ) (P : Region), c.times (pt y) = {t} ∧ Jd P ∧ P ⊆ half ∧ c.run '' Icc 0 t = closure P

theorem arm_of {K : ℝ} {w : Word} {z : ℂ} {h : HField} (H1 : N44_3Fin.betweenArms K w z h) : Arm (N44_2Fin.highFill K w h) z := by
  obtain ⟨-, -, -, -, -, -, -, h1, -, h2, t, h3, h4⟩ := H1
  have ht : (N44_2Fin.highFill K w h).times (pt z) = {t} := Subset.antisymm (fun s hs => h4 s hs) (singleton_subset_iff.2 h3)
  refine ⟨t, _, ht, jd_of h1, inter_subset_left, ?_⟩
  rw [← h2]
  show _ = ((N44_2Fin.highFill K w h).part 0 ((N44_2Fin.highFill K w h).firstTime {pt z})).trace
  rw [first_of_times ht, N36_2Fin.trace_zero _ h3.1]

/-- The clock of the reversed curve. -/
theorem rev_clock {a b : Curve} (h : b.start ≠ b.finish) (e : b.map exchange = a.rev) :
    ∃ e : I ≃o I, ∀ t : I, a.run (e t) = exchange (b.run (1 - t)) := by
  obtain ⟨e₁, h1⟩ := N48_3Fin.rev_run h
  refine ⟨e₁, fun t => ?_⟩
  rw [← h1, e, N6_5Fin.rev_rev]

theorem ne_pole_zero : pt 0 ≠ pole := OnePoint.coe_ne_infty _

theorem times_rev {a b : Curve} {e : I ≃o I} (he : ∀ t : I, a.run (e t) = exchange (b.run (1 - t))) {x : Sph} {s : ℝ} (h : b.times x = {s}) :
    ∃ t : I, (t : ℝ) = 1 - s ∧ a.times (exchange x) = {(e t : ℝ)} := by
  have hs : s ∈ b.times x := h ▸ mem_singleton s
  have hs1 : 1 - s ∈ I := ⟨by linarith [hs.1.2], by linarith [hs.1.1]⟩
  refine ⟨⟨1 - s, hs1⟩, rfl, ?_⟩
  ext t
  constructor
  · rintro ⟨ht, h1⟩
    obtain ⟨r, hr⟩ := e.surjective ⟨t, ht⟩
    have h2 : a.run (e r) = exchange x := by rw [hr]; exact h1
    rw [he] at h2
    have h3 : (1 - (r : ℝ)) ∈ b.times x := ⟨⟨by linarith [r.2.2], by linarith [r.2.1]⟩, exch_inj h2⟩
    rw [h] at h3
    have h4 : r = ⟨1 - s, hs1⟩ := Subtype.ext (by have : 1 - (r:ℝ) = s := h3; show (r:ℝ) = 1 - s; linarith)
    rw [← h4, hr]; exact mem_singleton t
  · rintro rfl
    refine ⟨(e _).2, ?_⟩
    rw [he]
    show exchange (b.run (1 - (1 - s))) = _
    rw [sub_sub_cancel, hs.2]

theorem img_rev {a b : Curve} {e : I ≃o I} (he : ∀ t : I, a.run (e t) = exchange (b.run (1 - t))) (t : I) :
    a.run '' Icc (e t) 1 = exchange '' (b.run '' Icc 0 (1 - t)) := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨q, hq⟩ := e.surjective ⟨r, (e t).2.1.trans hr.1, hr.2⟩
    have h1 : t ≤ q := e.le_iff_le.1 (by rw [hq]; exact hr.1)
    have h1' : (t : ℝ) ≤ q := h1
    refine ⟨b.run (1 - q), ⟨1 - q, ⟨by linarith [q.2.2], by linarith⟩, rfl⟩, ?_⟩
    rw [← he, hq]
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have h1 : 1 - r ∈ I := ⟨by linarith [hr.2, t.2.1], by linarith [hr.1]⟩
    refine ⟨e ⟨1 - r, h1⟩, ⟨e.le_iff_le.2 (show (t : ℝ) ≤ 1 - r by linarith [hr.2]), (e _).2.2⟩, ?_⟩
    rw [he]
    show exchange (b.run (1 - (1 - r))) = _
    rw [sub_sub_cancel]

/-- **The cuts**, from the two pasts at a dense list. -/
theorem cut_of {a b : Curve} {z : SeedList} (h1 : a.start = pt 0) (h2 : a.finish = pole) (h3 : a.trace = closure half) (h4 : a.times pole = {1})
    (h5 : b.start = pt 0) (h6 : b.finish = pole) (h7 : b.times pole = {1}) (e : b.map exchange = a.rev) (hz : inHalf z)
    (hd : a.denseVisits z) (ha : ∀ i, Arm a (z i)) (hb : ∀ i, Arm b (((-1 : ℝ) : ℂ) * (z i)⁻¹)) : Cut a := by
  obtain ⟨ε, he⟩ := rev_clock (by rw [h5, h6]; exact ne_pole_zero) e
  refine ⟨h1, h2, h3, ?_, h4, fun p q hp hpq hq => ?_⟩
  · obtain ⟨t, ht, h8⟩ := times_rev he h7
    have h9 : t = 0 := Subtype.ext (by rw [ht]; simp)
    have h10 : exchange pole = pt 0 := by rw [← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]
    rw [h10, h9, show ε 0 = 0 from map_bot ε] at h8
    exact h8
  · obtain ⟨t, ⟨i, rfl⟩, ht⟩ : ∃ t ∈ range fun i => a.firstTime {pt (z i)}, t ∈ Ioo p q := by
      have hm : (p + q) / 2 ∈ I := ⟨by linarith, by linarith⟩
      obtain ⟨t, h1, h2⟩ := mem_closure_iff.1 (hd.2 hm) (Ioo p q) isOpen_Ioo ⟨by linarith, by linarith⟩
      exact ⟨t, h2, h1⟩
    obtain ⟨s, P, h8, h9, h10, h11⟩ := ha i
    obtain ⟨r, Q, k8, k9, k10, k11⟩ := hb i
    have hs : a.firstTime {pt (z i)} = s := first_of_times h8
    have ht : a.firstTime {pt (z i)} ∈ Ioo p q := ht
    rw [hs] at ht
    have hzi : z i ∈ H := hz.1.1 ⟨i, rfl⟩
    have hz0 : z i ≠ 0 := fun h => by have : (0:ℝ) < (z i).im := hzi; rw [h] at this; simp at this
    have hx : exchange (pt (((-1 : ℝ) : ℂ) * (z i)⁻¹)) = pt (z i) := by
      rw [← N17_2Raw.exchange_pt hz0, N3_2.exchange_exchange]
    obtain ⟨t, k1, k2⟩ := times_rev he k8
    rw [hx, h8] at k2
    have k3 : s = ε t := singleton_injective k2
    have k4 := img_rev he t
    rw [show 1 - (t:ℝ) = r by rw [k1]; ring, k11, ← cl_exch, ← k3] at k4
    refine ⟨s, ht, z i, P, exchange '' Q, hzi, h8, h9, jd_exch k9, h10, ?_, h11, k4, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact N17_2Raw.mapsTo_exchange_half (k10 hx)
    · rw [disjoint_iff_inter_eq_empty]
      by_contra hne
      have ho : IsOpen (P ∩ exchange '' Q) := h9.1.inter (jd_exch k9).1
      have ho' : IsOpen ((P ∩ exchange '' Q) \ {pt (z i)}) := ho.sdiff isClosed_singleton
      have hne' : ((P ∩ exchange '' Q) \ {pt (z i)}).Nonempty := by
        obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
        obtain ⟨v, hv, rfl⟩ := h10 hx.1
        have h12 : (pt ⁻¹' (P ∩ exchange '' Q)) ∈ 𝓝 v := (ho.preimage OnePoint.continuous_coe).mem_nhds hx
        obtain ⟨y, hy, hy'⟩ := (infinite_of_mem_nhds v h12).exists_notMem_finite (finite_singleton (z i))
        exact ⟨pt y, hy, fun h => hy' (OnePoint.coe_injective h)⟩
      obtain ⟨x, hx⟩ := hne'
      obtain ⟨v, hv, rfl⟩ := h10 hx.1.1
      obtain ⟨_, hy, ⟨k, rfl⟩⟩ := mem_closure_iff.1 (hz.1.2 hv) _ (ho'.preimage OnePoint.continuous_coe) hx
      have m1 : pt (z k) ∈ a.run '' Icc 0 s := h11 ▸ subset_closure hy.1.1
      have m2 : pt (z k) ∈ a.run '' Icc s 1 := k4 ▸ subset_closure hy.1.2
      obtain ⟨u, hu, hu'⟩ := m1
      obtain ⟨v, hv, hv'⟩ := m2
      have hs1 : s ∈ I := (h8 ▸ mem_singleton s : s ∈ a.times (pt (z i))).1
      obtain ⟨T, -, hT⟩ := hd.1 k
      have e1 := hT u ⟨⟨hu.1, hu.2.trans hs1.2⟩, hu'⟩
      have e2 := hT v ⟨⟨hs1.1.trans hv.1, hv.2⟩, hv'⟩
      have e3 : u = s := le_antisymm hu.2 (by rw [e1, ← e2]; exact hv.1)
      rw [e3] at hu'
      exact hy.2 (hu'.symm.trans (h8 ▸ mem_singleton s : s ∈ a.times (pt (z i))).2)

section Law

variable {K : ℝ} {w : Word}

theorem back_ae {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} {X : A → B} (h : HasLawOn μ X ν)
    {q : B → Prop} (hq : ∀ᵐ y ∂ν, q y) : ∀ᵐ x ∂μ, q (X x) := by
  rw [← h.2] at hq; exact ae_of_ae_map h.1 hq

/-- What is used of the filling of one word. -/
structure Rd (K : ℝ) (w : Word) : Prop where
  rng : ∀ᵐ g ∂w.field K, (N44_2Fin.highFill K w g).start = pt 0 ∧ (N44_2Fin.highFill K w g).finish = pole ∧ (N44_2Fin.highFill K w g).trace = closure half
  vis : ∀ z, inHalf z → ∀ᵐ g ∂w.field K, (N44_2Fin.highFill K w g).denseVisits z
  pol : ∀ᵐ g ∂w.field K, (N44_2Fin.highFill K w g).times pole = {1}
  arm : ∀ v ∈ H, ∀ᵐ g ∂w.field K, Arm (N44_2Fin.highFill K w g) v

theorem rd_of {U : Window} {f : SphereMap} (h1 : N44_2Fin.highConclusion K w U f) (h2 : N44_2Fin.highProjections K w U f)
    (h3 : ∀ z ∈ H, ∀ᵐ h ∂w.field K, N44_3Fin.betweenArms K w z h) : Rd K w where
  rng := h1.1.2.2.1
  vis z hz := (h1.1.2.2.2.2 z hz).mono fun _ h => h.2.1
  pol := h2.2.1
  arm v hv := (h3 v hv).mono fun _ => arm_of

/-- The two words, and the reversal. -/
structure Rr (K : ℝ) (w : Word) : Prop where
  one : Rd K w
  two : Rd K (w.complement K)
  law : HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K)
  rev : ∀ᵐ g ∂w.field K, (N44_2Fin.highFill K (w.complement K) (exchangeSigned K g)).map exchange = (N44_2Fin.highFill K w g).rev
  gra : N44_2Fin.highFill K w =ᵐ[w.field K] graphPath K w

/-- What 44.3 says about one word. -/
def Bb (K : ℝ) (j : Word) (U : Window) (F : SphereMap) : Prop :=
  N44_2Fin.highConclusion K j U F ∧ N44_2Fin.highProjections K j U F ∧ ∀ z ∈ H, ∀ᵐ h ∂j.field K, N44_3Fin.betweenArms K j z h

theorem bb_of (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) (hw : w.filling K) (hn : w.nonneg) {U : Window} {a b : Sph} {f : SphereMap}
    (hb : Bornology.IsBounded (points U)) (hf : StripChart f (onSphere U) a b) : Bb K w U f ∧ Bb K (w.complement K) U (f ∘ exchange) :=
  h44 K w U a b f hK hw hn hb hf

theorem Bb.rd {U : Window} {f : SphereMap} (h : Bb K w U f) : Rd K w := rd_of h.1 h.2.1 h.2.2

theorem Bb.law {U : Window} {f : SphereMap} (h : Bb K w U f) : N44_1Fin.reverseHigh N43_3Fin.flip K w U f := h.1.2.2.2

theorem Bb.gra {U : Window} {f : SphereMap} (h : Bb K w U f) (hw : w.filling K) : N44_2Fin.highFill K w =ᵐ[w.field K] graphPath K w := (h.2.1.2.2.2 hw).1

theorem bdd_disc : Bornology.IsBounded (points dWin) := by
  rw [show points dWin = D from isOpen_ball.interior_eq]; exact isBounded_ball

theorem rr_of (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) (hw : w.filling K) (hn : w.nonneg) : Rr K w := by
  obtain ⟨f, a, b, hf⟩ := N43_3Fin.exists_strip
  obtain ⟨h1, h2⟩ := bb_of h44 hK hw hn bdd_disc hf
  obtain ⟨h3, h4⟩ := h1.law
  exact ⟨h1.rd, h2.rd, h3, h4.mono fun g h => h.1, h1.gra hw⟩

theorem conj_H {v : ℂ} (hv : v ∈ H) : ((-1 : ℝ) : ℂ) * v⁻¹ ∈ H := by
  have hz0 : v ≠ 0 := fun h => by have : (0:ℝ) < v.im := hv; rw [h] at this; simp at this
  have := N17_2Raw.mapsTo_exchange_half ⟨v, hv, rfl⟩
  rw [N17_2Raw.exchange_pt hz0] at this
  obtain ⟨u, hu, e⟩ := this
  exact OnePoint.coe_injective e ▸ hu

/-- **The filling of a word of the band has cuts.** -/
theorem Rr.cut (R : Rr K w) : ∀ᵐ g ∂w.field K, Cut (N44_2Fin.highFill K w g) := by
  obtain ⟨z, hz, -⟩ := N44_1Fin.list_through N29_8Plane.I_mem
  have hzi : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  have b1 : ∀ᵐ g ∂w.field K, ∀ i, Arm (N44_2Fin.highFill K w g) (z i) := ae_all_iff.2 fun i => R.one.arm _ (hzi i)
  have b2 : ∀ᵐ g ∂w.field K, ∀ i, Arm (N44_2Fin.highFill K (w.complement K) (exchangeSigned K g)) (((-1 : ℝ) : ℂ) * (z i)⁻¹) :=
    ae_all_iff.2 fun i => back_ae R.law (R.two.arm _ (conj_H (hzi i)))
  have b3 := back_ae R.law R.two.rng
  have b4 := back_ae R.law R.two.pol
  filter_upwards [R.one.rng, R.one.vis z hz, R.rev, R.one.pol, b1, b2, b3, b4] with g ⟨e1, e2, e3⟩ e4 e5 e6 e7 e8 ⟨e9, e10, _⟩ e11
  exact cut_of e1 e2 e3 e6 e9 e10 e11 e5 hz e4 e7 e8

theorem crit_nonneg (hK : 8 ≤ K) : (criticalPair K).nonneg := by
  intro s r hr
  show 0 ≤ (Word.adjacent (crit K) (crit K)).cum s r
  rw [N5_3Fin.cum_adjacent _ _ s hr]
  have : 0 ≤ crit K := by unfold crit; linarith
  cases s <;> exact this

/-- **The law of the signed field of a gap.** -/
theorem gap_signed (hK : 4 < K) : (gapHeights (dual K)).law.map (N48_4Fin.sgn K) = (criticalPair K).field K := by
  have hK0 : 0 < K := by linarith
  have hk := N36_2Fin.flw hK
  obtain ⟨a1, a2⟩ := N47_2Fin.gff_of_law (N40_4Fin.heights_valid (dual K))
  have h1 : (gapHeights (dual K)).law.map (fun f => shift f (π * chi (dual K))) = (plainHeights (dual (dual K))).law := by
    have hv : (plainHeights (dual (dual K))).valid := fun x hx => by
      have hx0 : x ≠ 0 := by simpa [plainHeights] using hx
      rcases lt_or_gt_of_ne hx0 with h | h
      · filter_upwards [gt_mem_nhds h] with z hz; simp [plainHeights, h, hz]
      · filter_upwards [lt_mem_nhds h] with z hz; simp [plainHeights, not_lt.2 h.le, not_lt.2 (le_of_lt hz)]
    refine ExtMillerWu.map_field hk hv (InteractingSLE.WangWu.isGFFWithBoundaryData_congr (fun x _ => ?_) (N14_1.gff_boundary_shift a2 _))
    show (if x < 0 then IGBlueprint.lp (dual K) else -IGBlueprint.lp (dual K)) - π * chi (dual K) + π * chi (dual K) = if x < 0 then lam _ else -lam _
    rw [sub_add_cancel]; rfl
  have h2 := N48_1Fin.law_outPair (G := fun _ => (default : Curve)) hK0 measurable_const
  have h3 := congrArg (Measure.map Prod.fst) h2
  have h5 : Measurable fun g : HField => (g, N48_1Fin.pairG K (fun _ => (default : Curve)) g) :=
    measurable_id.prodMk (N48_1Fin.meas_pairG measurable_const)
  rw [Measure.map_map measurable_fst (N48_1Fin.meas_outPair measurable_const), Measure.map_map measurable_fst h5] at h3
  have h4 : (Prod.fst ∘ fun g : HField => (g, N48_1Fin.pairG K (fun _ => (default : Curve)) g)) = id := rfl
  rw [h4, Measure.map_id] at h3
  have h6 : Measurable fun f : HField => shift f (π * chi (dual K)) := N25_2.measurable_add_fld _
  rw [← h3, ← h1, Measure.map_map (measurable_fst.comp (N48_1Fin.meas_outPair measurable_const)) h6]
  rfl

/-- The chord of the gap, from `0` to the pole. -/
def chd (K : ℝ) (f : HField) : Curve := graphPath K (criticalPair K) (N48_4Fin.sgn K f)

/-- **The chord of a gap has cuts.** -/
theorem cut_ae (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) : ∀ᵐ f ∂(gapHeights (dual K)).law, Cut (chd K f) := by
  have hK4 : 4 < K := by linarith
  have R := rr_of h44 hK (N42_4Fin.crit_filling hK4) (crit_nonneg hK)
  have h3 : ∀ᵐ g ∂(criticalPair K).field K, Cut (graphPath K (criticalPair K) g) := by
    filter_upwards [R.cut, R.gra] with g a1 a2 using a2 ▸ a1
  rw [← gap_signed hK4] at h3
  exact ae_of_ae_map (N48_4Fin.meas_sgn K).aemeasurable h3

theorem once_ae (h44 : N44_3Fin.Statement) (hK : 8 ≤ K) {v : ℂ} (hv : v ∈ H) :
    ∀ᵐ f ∂(gapHeights (dual K)).law, ∃ t, (chd K f).times (pt v) = {t} := by
  have hK4 : 4 < K := by linarith
  have R := rr_of h44 hK (N42_4Fin.crit_filling hK4) (crit_nonneg hK)
  have h3 : ∀ᵐ g ∂(criticalPair K).field K, ∃ t, (graphPath K (criticalPair K) g).times (pt v) = {t} := by
    filter_upwards [R.one.arm v hv, R.gra] with g ⟨t, _, a1, _⟩ a2 using a2 ▸ ⟨t, a1⟩
  rw [← gap_signed hK4] at h3
  exact ae_of_ae_map (N48_4Fin.meas_sgn K).aemeasurable h3

end Law

end IGBlueprint.Lib.N46_3Fin
