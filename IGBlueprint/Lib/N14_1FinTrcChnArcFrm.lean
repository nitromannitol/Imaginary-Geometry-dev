import IGBlueprint.Lib.N14_1FinTrcChnArcPok
import IGBlueprint.Lib.N14_1FinTrcChnArcSlo

/-!
# The frame in the plane, read in the chart of one chord

`Frm s P Q a β u v`: two disjoint crosscuts `β i` of the half plane from the wall `s` to the other wall, off the exterior parts of both tests, with
the functions `u` (`1` on the cuts, `0` on the records) and `v` (`1` on the crossing of the chord, `0` on the walls and on the curves).
`bas_of`: for one curve `X` and one lower part `ℓ` the parts of the `β i` up to `X`, read in the chart of the region, are the cuts of `Bas`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N9_3Fin (ext Cht)
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not half_cases outS_dom outS_cht pull_arc exch_ray Dom)
open IGBlueprint.Lib.N11_3Fin (seg run_cont)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The part of the box in which the crossings are. -/
def core (E : EndBox) : Set Sph := E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}

structure Frm (s : Side) (P Q : Tst) (a : ℝ) (β : Bool → ℝ → Sph) (u v : ℂ → ℝ) : Prop where
  cont : ∀ i, ContinuousOn (β i) I
  inj : ∀ i, InjOn (β i) I
  zero : ∀ i, β i 0 ∈ s.physicalRay
  one : ∀ i, β i 1 ∈ s.opp.physicalRay
  up : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, β i t ∈ half
  dis : ∀ i, Disjoint (β i '' I) (β (!i) '' I)
  offP : ∀ i, ∀ t ∈ I, β i t ∉ P.U
  offQ : ∀ i, ∀ t ∈ I, β i t ∉ Q.U
  u1 : ∀ i, ∀ t ∈ I, ext u (β i t) = 1
  uR : ∀ p ∈ Q.R, ext u p = 0
  uh : ∀ p, high (5 * a) p → ext u p = 0
  v1 : ∀ p ∈ core Q.E, ext v p = 1
  vX : ∀ p, p ∈ P.U ∨ p ∈ core P.E ∨ p ∈ P.R → ext v p = 0
  vw : ∀ p, p ∉ half → ext v p = 0
  sepP : Disjoint Q.R P.U
  sepQ : Disjoint Q.R Q.U

variable {s : Side} {P Q : Tst} {a : ℝ} {β : Bool → ℝ → Sph} {u v : ℂ → ℝ} {X : Curve} {d : ChordData} {c : Stage} {t : ℝ≥0} {ℓ : Curve}

/-- The curves of the test have `v = 0`. -/
theorem Frm.vcrv (h : Frm s P Q a β u v) (hP : P.ok) (hX : P.good X) {p : Sph} (hp : p ∈ X.trace) : ext v p = 0 := by
  obtain ⟨T, hT, t1, t2⟩ := good_split hP hX
  obtain ⟨r, hr, rfl⟩ := hp
  rcases le_total r T with h1 | h1
  · rcases t1 r ⟨hr.1, h1⟩ with h2 | h2
    · exact h.vX _ (.inl h2)
    · exact h.vX _ (.inr (.inl h2))
  · exact h.vX _ (.inr (.inr (t2 r ⟨h1, hr.2⟩)))

/-- The first point of `β i` on the curve. -/
theorem Frm.first (h : Frm s P Q a β u v) (hc : Cur s X) (hd : OutS s X d) (i : Bool) : ∃ e ∈ Ioc (0 : ℝ) 1, IsLeast {r ∈ I | β i r ∈ X.trace} e ∧
    β i e ∈ X.openTrace ∧ ∀ r ∈ Ioo 0 e, β i r ∈ d.f '' half := by
  obtain ⟨e, he, h1, h2, h3⟩ := (outS_dom hc hd).first (h.cont i) (h.zero i) (h.one i) (h.up i)
  refine ⟨e, he, ⟨⟨⟨he.1.le, he.2⟩, N14_1FinTrcFwd.open_sub X h1⟩, fun r hr => ?_⟩, h1, fun r hr => ?_⟩
  · by_contra h4; exact h2 r ⟨hr.1.1, not_le.1 h4⟩ hr.2
  · obtain ⟨p, hp, e'⟩ := h3 r hr
    exact ⟨_, N9_3Fin.cht_exchange.up hp, e'⟩

/-- **The cuts in the region of one curve.** -/
theorem Frm.pull (h : Frm s P Q a β u v) (hc : Cur s X) (hd : OutS s X d) {i : Bool} {e : ℝ} (he : IsLeast {r ∈ I | β i r ∈ X.trace} e) :
    ∃ (κ : ℝ → ℂ) (y₁ y₀ : ℝ), Cx κ y₁ y₀ ∧ y₁ ∈ s.ray ∧ y₀ ∈ s.opp.ray ∧ 0 < e ∧ e ≤ 1 ∧ ∀ r ∈ I, d.f (pt (κ r)) = β i (e * r) := by
  obtain ⟨e', he', h1, h2, h3⟩ := h.first hc hd i
  obtain rfl := he.unique h1
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, e₁⟩ : β i 0 ∈ bank d.f s := by rw [hd.ray]; exact h.zero i
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, e₀⟩ : β i e ∈ bank d.f s.opp := by rw [hd.crv]; exact h2
  have scl : ∀ r ∈ I, e * r ∈ I := fun r hr => ⟨mul_nonneg he'.1.le hr.1, by nlinarith [he'.1, he'.2, hr.1, hr.2]⟩
  obtain ⟨κ, hκ, hκf⟩ := pull_arc (outS_cht hc hd) (α := fun r => β i (e * r)) ((h.cont i).comp (by fun_prop) scl)
    (fun r hr r' hr' e'' => mul_left_cancel₀ he'.1.ne' (h.inj i (scl r hr) (scl r' hr') e''))
    (fun r hr => h3 _ ⟨mul_pos he'.1 hr.1, by nlinarith [hr.2, he'.1]⟩) (y₁ := y₁) (y₀ := y₀)
    (by simp only [mul_zero]; exact e₁.symm) (by simp only [mul_one]; exact e₀.symm) (N14_1FinTrcFwd.ray_mul hy₁ hy₀)
  exact ⟨κ, y₁, y₀, hκ.cx, hy₁, hy₀, he'.1, he'.2, hκf⟩

/-- What is known of the cuts of one chord. -/
structure One (s : Side) (Q : Tst) (β : Bool → ℝ → Sph) (X : Curve) (d : ChordData) (c : Stage) (t : ℝ≥0) (ℓ : Curve) (κ : Bool → ℝ → ℂ)
    (y₁ y₀ : Bool → ℝ) (u₁ : ℝ) (e : Bool → ℝ) : Prop where
  bas : Bas s (c.zipChart t) (slit c t) κ y₁ y₀ u₁
  least : ∀ i, IsLeast {r ∈ I | β i r ∈ X.trace} (e i)
  mem : ∀ i, 0 < e i ∧ e i ≤ 1
  val : ∀ i, ∀ r ∈ I, d.f (pt (κ i r)) = β i (e i * r)
  crsE : crs Q.E ℓ = seg (d.f ∘ slit c t) u₁ 1
  crsT : (crs Q.E ℓ).trace = (d.f ∘ slit c t) '' Icc u₁ 1
  inU : ∀ r ∈ Icc 0 u₁, d.f (slit c t r) ∈ Q.U
  inC : ∀ r ∈ Icc u₁ 1, d.f (slit c t r) ∈ core Q.E
  lt : u₁ < 1

theorem aft_slt {E : EndBox} (hA : Aft d E c t ℓ) : Slt (c.zipChart t) (slit c t) := slt_of hA.rat hA.pos hA.slit

theorem aft_clock {E : EndBox} (hA : Aft d E c t ℓ) (hF : Cht d.f) : ℓ = Curve.ofFun (d.f ∘ slit c t) ∧ ContinuousOn (d.f ∘ slit c t) I ∧
    InjOn (d.f ∘ slit c t) I := by
  have hS := (aft_slt hA)
  refine ⟨?_, hF.cont.comp hS.scont fun r hr => (hS.sub r hr).1, fun r hr r' hr' e => hS.sinj hr hr' (hF.inj (hS.sub r hr).1 (hS.sub r' hr').1 e)⟩
  rw [← hA.eq, segment_slit]
  have := N11_3Fin.seg_map (F := slit c t) (g := d.f) hS.scont (x := 0) (y := 1) Bas.i0 Bas.i1 (fun r hr => (hS.sub r hr).1) hF.cont
  rwa [N11_3Fin.seg_all, N11_3Fin.seg_all] at this

theorem bas_of (h : Frm s P Q a β u v) (hP : P.ok) (hQ : Q.ok) (hc : Cur s X) (hX : P.good X) (hd : OutS s X d) (hA : Aft d Q.E c t ℓ) (hℓ : LowG Q ℓ)
    (hW : ∃ K : Set Sph, IsPreconnected K ∧ K ⊆ closure half ∧ pt 0 ∈ K ∧ pole ∈ K ∧ ∀ p ∈ K, ext u (d.f (c.zipChart t p)) = 0) :
    ∃ κ y₁ y₀ u₁ e, One s Q β X d c t ℓ κ y₁ y₀ u₁ e := by
  have hF := outS_cht hc hd
  have hS := (aft_slt hA)
  obtain ⟨k1, k2, -⟩ := aft_clock hA hF
  obtain ⟨u₁, hu₁, c1, c2, c3, -, -⟩ := low_clock hQ k2 k1 hℓ
  choose e he₀ he using fun i => h.first hc hd i
  choose κ y₁ y₀ q1 q2 q3 q4 q5 q6 using fun i => h.pull hc hd (he i).1
  have scl : ∀ i, ∀ r ∈ I, e i * r ∈ I := fun i r hr => ⟨mul_nonneg (q4 i).le hr.1, by nlinarith [q4 i, q5 i, hr.1, hr.2]⟩
  have inC : ∀ r ∈ Icc u₁ 1, d.f (slit c t r) ∈ core Q.E := fun r hr => hℓ.mid (c3 ▸ ⟨r, hr, rfl⟩)
  refine ⟨κ, y₁, y₀, u₁, e, ⟨hS, q1, q2, q3, fun i => ?_, ⟨hu₁.1, hu₁.2.le⟩, fun r hr i x hx e1 => ?_, fun r hr => ?_, ?_⟩, fun i => (he i).1,
    fun i => ⟨q4 i, q5 i⟩, q6, c1, c3, c2, inC, hu₁.2⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', e1⟩
    have h1 := q6 i r hr
    rw [← e1, q6 (!i) r' hr'] at h1
    exact disjoint_left.1 (h.dis i) ⟨_, scl i r hr, rfl⟩ ⟨_, scl _ r' hr', h1⟩
  · refine h.offQ i _ (scl i x hx) ?_
    rw [← q6 i x hx, ← e1]; exact c2 r hr
  · have hrI : r ∈ I := ⟨hu₁.1.trans hr.1, hr.2⟩
    have h1 := h.v1 _ (inC r hr)
    obtain ⟨h2, h3⟩ := hS.sub r hrI
    rcases half_cases h2 with h4 | h4 | ⟨x, h4⟩
    · exact h4
    · exact absurd h4 h3
    · exfalso
      rw [h4] at h1
      rcases N14_1FinTrcFwd.ray_or x s with rfl | h5 | h5
      · obtain ⟨U, hU⟩ := hd.strip
        rw [ray_zero, hU.1.2.1, h.vw _ (by rw [← ray_zero]; exact real_not 0)] at h1
        exact zero_ne_one h1
      · have h6 : d.f (realPt x) ∈ s.physicalRay := hd.ray ▸ ⟨_, ⟨x, h5, rfl⟩, rfl⟩
        rw [h.vw _ (N14_1FinTrcFwd.ray_pt h6).2.2] at h1
        exact zero_ne_one h1
      · have h6 : d.f (realPt x) ∈ X.openTrace := hd.crv ▸ ⟨_, ⟨x, h5, rfl⟩, rfl⟩
        rw [h.vcrv hP hX (N14_1FinTrcFwd.open_sub X h6)] at h1
        exact zero_ne_one h1
  · obtain ⟨K, w1, w2, w3, w4, w5⟩ := hW
    refine ⟨K, w1, w2, w3, w4, fun p hp i x hx e1 => ?_⟩
    have h1 := w5 p hp
    rw [e1, q6 i x hx, h.u1 i _ (scl i x hx)] at h1
    exact one_ne_zero h1

/-- The points of the slit on the cuts, read in the plane. -/
theorem One.hits {κ : Bool → ℝ → ℂ} {y₁ y₀ : Bool → ℝ} {u₁ : ℝ} {e : Bool → ℝ} (h : One s Q β X d c t ℓ κ y₁ y₀ u₁ e) (hF : Cht d.f) (i : Bool) (j : Side) :
    {r ∈ I | pt (ori s j (κ i) r) ∈ slit c t '' I} = {r ∈ I | ori s j (fun r => β i (e i * r)) r ∈ (crs Q.E ℓ).trace} := by
  ext r
  refine and_congr_right fun hr => ?_
  obtain ⟨r', hr', e1, e2⟩ := ori_mem s j (κ i) hr
  obtain ⟨r'', hr'', e3, e4⟩ := ori_mem s j (fun r => β i (e i * r)) hr
  rw [e1, e3, e4, ← e2, ← h.val i r' hr', h.crsT]
  constructor
  · rintro ⟨x, hx, e5⟩
    rcases le_total x u₁ with h1 | h1
    · exact absurd e5 (h.bas.pre x ⟨hx.1, h1⟩ i r' hr')
    · exact ⟨x, ⟨h1, hx.2⟩, congrArg d.f e5⟩
  · rintro ⟨x, hx, e5⟩
    have hxI : x ∈ I := ⟨h.bas.mem.1.trans hx.1, hx.2⟩
    refine ⟨x, hxI, hF.inj (h.bas.slt.sub x hxI).1 ?_ e5⟩
    refine N6_1.pt_mem_closure_half' ?_
    rcases hr'.1.eq_or_lt with h1 | h1
    · rw [← h1, (h.bas.cx i).zero]; simp
    rcases hr'.2.eq_or_lt with h2 | h2
    · rw [h2, (h.bas.cx i).one]; simp
    · exact ((h.bas.cx i).up _ ⟨h1, h2⟩).le

end IGBlueprint.Lib.N14_1FinTrc
