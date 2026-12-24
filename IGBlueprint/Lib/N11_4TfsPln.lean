import IGBlueprint.Lib.N11_4TfsKep
import IGBlueprint.Lib.N11_4AwcChd

/-! # Node 11.4, the two sides of a chord: the picture in the plane

`Pln`: two simple paths `c s` in the closed half plane from `0` to infinity, their first visits `u s` of the circle of radius `R`, and a chart `φ` of a
domain off them with `φ 0 = 0`, which has `c left` on the left of `0` and `c right` on the right.

`apart`: let `V` be a domain off the near arcs which holds the far points and the points of `φ` near `0`. Then no path off `V` joins the two near arcs
off `0`. So the near arcs meet at `0` only (`only`). -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Rba (Jnd Rim Mid)
open IGBlueprint.Lib.N11_4Awc (Low low_sub low_off low_conn low_dense low_nonempty jnd_piece)
open IGBlueprint.Lib.N11_4Rch (pt_half)

/-- The points of norm less than `R`. -/
def Dsk (R : ℝ) : Set Sph := pt '' ball (0 : ℂ) R

/-- The points of the half plane of norm more than `R`. -/
def Far (R : ℝ) : Set Sph := pt '' {z : ℂ | 0 < z.im ∧ R < ‖z‖}

/-- Two paths, their first visits of the circle, and a chart between them. -/
structure Pln (R r : ℝ) (c : Side → ℝ → Sph) (u : Side → ℝ) (φ : SphereMap) (U : Set Sph) : Prop where
  rpos : 0 < r
  rR : r < R
  cont : ∀ s, ContinuousOn (c s) (Icc 0 1)
  inj : ∀ s, InjOn (c s) (Icc 0 1)
  zero : ∀ s, c s 0 = pt 0
  one : ∀ s, c s 1 = pole
  cl : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, c s t ∈ closure half
  mem : ∀ s, u s ∈ Ioo (0 : ℝ) 1
  hit : ∀ s, ‖value (c s (u s))‖ = R
  first : ∀ s, ∀ t ∈ Ico 0 (u s), c s t ∈ Dsk R
  late : ∀ s, ∀ t ∈ Icc (u s) 1, c s t ∉ Dsk r
  chart : Extended φ half U
  sub : U ⊆ half \ ⋃ s, c s '' Icc 0 1
  start : φ (pt 0) = pt 0
  neg : ∀ᶠ x : ℝ in 𝓝 0, x < 0 → φ (realPt x) ∈ c .left '' Icc 0 1
  pos : ∀ᶠ x : ℝ in 𝓝 0, 0 < x → φ (realPt x) ∈ c .right '' Icc 0 1
  far : (U ∩ Far R).Nonempty

/-- The near arc. -/
def NA (c : Side → ℝ → Sph) (u : Side → ℝ) (s : Side) : Set Sph := c s '' Icc 0 (u s)

theorem dsk_open (R : ℝ) : IsOpen (Dsk R) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
theorem zero_dsk {R : ℝ} (h : 0 < R) : pt 0 ∈ Dsk R := ⟨0, mem_ball_self h, rfl⟩
theorem dsk_nhds {R : ℝ} (h : 0 < R) : Dsk R ∈ 𝓝 (pt 0) := (dsk_open R).mem_nhds (zero_dsk h)
theorem mem_dsk {R : ℝ} {z : ℂ} : pt z ∈ Dsk R ↔ ‖z‖ < R :=
  ⟨fun ⟨w, hw, e⟩ => by rw [← OnePoint.coe_injective e]; exact mem_ball_zero_iff.1 hw, fun h => ⟨z, mem_ball_zero_iff.2 h, rfl⟩⟩
theorem far_half {R : ℝ} : Far R ⊆ half := by rintro _ ⟨z, hz, rfl⟩; exact pt_half.2 hz.1

theorem far_conn {R : ℝ} (hR : 0 < R) : IsPreconnected (Far R) :=
  (N11_4.isConnected_exterior R hR).image _ OnePoint.continuous_coe.continuousOn

theorem zero_off : (pt 0 : Sph) ∉ half := fun h => lt_irrefl (0 : ℝ) (by simpa using pt_half.1 h)
theorem real_cl (x : ℝ) : realPt x ∈ closure half := StrongMarkov.pt_mem_closure_half' (by simp)
theorem real_off (x : ℝ) : realPt x ∉ half := fun h => lt_irrefl (0 : ℝ) (by simpa using pt_half.1 h)

/-- A closed set which holds the outside of the half plane, and a component of its complement which holds the far points. -/
structure Off (R : ℝ) (K V : Set Sph) : Prop where
  closed : IsClosed K
  conn : IsPreconnected K
  loc : SphereRiemann.LocConn K
  low : halfᶜ ⊆ K
  comp : IsComp Kᶜ V
  far : Far R ⊆ V

namespace Off
variable {R : ℝ} {K V : Set Sph} (D : Off R K V)
include D

theorem off {p : Sph} (h : p ∈ V) : p ∉ K := by
  obtain ⟨z, -, e⟩ := D.comp
  exact connectedComponentIn_subset _ _ (e ▸ h)

theorem sub : V ⊆ half := fun _ h => by_contra fun k => D.off h (D.low k)

theorem grow {S : Set Sph} (hS : IsPreconnected S) (hs : ∀ p ∈ S, p ∉ K) {q : Sph} (hq : q ∈ S) (hq' : q ∈ V) : S ⊆ V := by
  obtain ⟨z, -, e⟩ := D.comp
  rw [e] at hq' ⊢
  rw [connectedComponentIn_eq hq']
  exact hS.subset_connectedComponentIn hq hs

theorem opn : IsOpen V := by
  obtain ⟨z, -, e⟩ := D.comp
  rw [e]; exact D.closed.isOpen_compl.connectedComponentIn

theorem pole_cl : pole ∈ closure V := by
  refine closure_mono D.far (N15_3Acc.pole_mem_closure fun S => ?_)
  refine ⟨((max (max R S) 0 + 1 : ℝ) : ℂ) * I, ⟨by simp; positivity, ?_⟩, ?_⟩
  all_goals
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := le_max_left (max R S) 0
    have h2 := le_max_left R S
    have h3 := le_max_right R S
    linarith

theorem real_mem_cl {x : ℝ} (hx : R < |x|) : realPt x ∈ closure V := by
  refine closure_mono D.far ?_
  have h1 : Tendsto (fun t : ℝ => pt ((x : ℂ) + t * I)) (𝓝[>] 0) (𝓝 (realPt x)) := by
    have : Continuous fun t : ℝ => pt ((x : ℂ) + t * I) := OnePoint.continuous_coe.comp (by fun_prop)
    have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [realPt] using h2
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ⟨_, ⟨by simpa using ht, ?_⟩, rfl⟩
  refine hx.trans_le ?_
  have := abs_re_le_norm ((x : ℂ) + t * I)
  simpa using this

/-- A chart of the domain with infinity at infinity. -/
theorem chart : ∃ g, Extended g half V ∧ g pole = pole ∧ g (pt 0) ≠ pole := by
  have hn : realPt (|R| + 1) ≠ pole := OnePoint.coe_ne_infty _
  have hl : R < |(|R| + 1)| := by
    have := le_abs_self R
    rw [abs_of_nonneg (by positivity)]; linarith
  obtain ⟨g, h1, h2, h3⟩ := N77_3Fin.exists_chordChart D.closed.isCompact ⟨⟨pole, D.low N15_3Acc.pole_mem_compl_half⟩, D.conn⟩
    ⟨_, D.low (real_off (|R| + 1)), pole, D.low N15_3Acc.pole_mem_compl_half, hn⟩ D.loc D.comp
    (a := realPt (|R| + 1)) (b := pole) ⟨D.real_mem_cl hl, fun h => real_off _ (D.sub h)⟩
    ⟨D.pole_cl, fun h => N15_3Acc.pole_mem_compl_half (D.sub h)⟩ hn
  exact ⟨g, h1, h3, h2 ▸ hn⟩

/-- **No path off the domain joins the two sides of `0`.** -/
theorem no_join {g : SphereMap} (hg : Extended g half V) (gp : g pole = pole) {y₀ a b : ℝ} (hy : g (realPt y₀) = pt 0) (ha : a < y₀)
    (hb : y₀ < b) (ma : Mid (g (realPt a))) (mb : Mid (g (realPt b))) (hne : g (realPt a) ≠ g (realPt b)) :
    ¬ Jnd V (value (g (realPt a))) (value (g (realPt b))) := by
  rintro (h | ⟨τ, t1, t2, t3, t4, t5⟩)
  · exact hne (by rw [← ma.pt_value, h, mb.pt_value])
  have hA : Low ∪ {pt 0, pole} ⊆ halfᶜ := union_subset low_sub (by
    rintro _ (rfl | rfl)
    · exact zero_off
    · exact N15_3Acc.pole_mem_compl_half)
  refine N11_4Rch.crosscut hg (fun h => N15_3Acc.pole_mem_compl_half (D.sub h)) ha hb t1 t2 (by rw [t3, ma.pt_value]) (by rw [t4, mb.pt_value])
    (fun t ht => (t5 ht).2.1) (N := Low ∪ {pt 0, pole}) (low_conn subset_union_left hA) ?_ ?_ (Or.inr (Or.inl hy)) (Or.inr (Or.inr gp))
  · exact disjoint_left.2 fun p h1 h2 => hA h1 (D.sub h2)
  · rintro t ht (h | h | h)
    · exact disjoint_left.1 low_off h (t5 ht).1
    · exact (t5 ht).2.2 (OnePoint.coe_injective h)
    · exact OnePoint.coe_ne_infty _ h

end Off

variable {R r : ℝ} {c : Side → ℝ → Sph} {u : Side → ℝ} {φ : SphereMap} {U : Set Sph}

namespace Pln
variable (P : Pln R r c u φ U)
include P

theorem Rpos : 0 < R := P.rpos.trans P.rR

theorem na_sub {s : Side} {t : ℝ} (h : t ∈ Icc 0 (u s)) : t ∈ Icc (0 : ℝ) 1 := ⟨h.1, h.2.trans (P.mem s).2.le⟩

theorem na_of {s : Side} {p : Sph} (h : p ∈ c s '' Icc 0 1) (h' : p ∈ Dsk r) : p ∈ NA c u s := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ⟨ht.1, not_lt.1 fun k => P.late s t ⟨k.le, ht.2⟩ h'⟩, rfl⟩

theorem na_cl {s : Side} {p : Sph} (h : p ∈ NA c u s) : p ∈ closure half := by
  obtain ⟨t, ht, rfl⟩ := h; exact P.cl s t (P.na_sub ht)

theorem mid {s : Side} {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : Mid (c s t) :=
  ⟨fun e => h.1.ne' (P.inj s (Ioo_subset_Icc_self h) ⟨le_rfl, zero_le_one⟩ (e.trans (P.zero s).symm)),
    fun e => h.2.ne (P.inj s (Ioo_subset_Icc_self h) ⟨zero_le_one, le_rfl⟩ (e.trans (P.one s).symm))⟩

/-- Two points of a near arc off `0` are joined on it. -/
theorem along {V : Set Sph} {s : Side} (hV : Disjoint (NA c u s) V) {p q : Sph} (hp : p ∈ NA c u s) (hq : q ∈ NA c u s) (p0 : p ≠ pt 0) (q0 : q ≠ pt 0) :
    Mid p ∧ Mid q ∧ Jnd V (value p) (value q) := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  have h0 : ∀ t ∈ Icc 0 (u s), c s t ≠ pt 0 → 0 < t := fun t ht h => ht.1.lt_of_ne fun e => h (by rw [← e, P.zero])
  have key : ∀ a ∈ Icc 0 (u s), ∀ b ∈ Icc 0 (u s), 0 < a → a ≤ b → Jnd V (value (c s a)) (value (c s b)) := fun a ha b hb h hab => by
    have hs : Icc a b ⊆ Icc 0 (u s) := Icc_subset_Icc ha.1 hb.2
    exact jnd_piece hab ((P.cont s).mono fun t ht => P.na_sub (hs ht)) ((P.inj s).mono fun t ht => P.na_sub (hs ht))
      (fun t ht => P.mid ⟨h.trans_le ht.1, (hs ht).2.trans_lt (P.mem s).2⟩)
      fun t ht => ⟨P.cl s t (P.na_sub (hs ht)), disjoint_left.1 hV ⟨t, hs ht, rfl⟩⟩
  refine ⟨P.mid ⟨h0 a ha p0, ha.2.trans_lt (P.mem s).2⟩, P.mid ⟨h0 b hb q0, hb.2.trans_lt (P.mem s).2⟩, ?_⟩
  rcases le_total a b with h | h
  · exact key a ha b hb (h0 a ha p0) h
  · exact (key b hb a ha (h0 b hb q0) h).symm

theorem val_near {Ω : Set Sph} (h : Ω ∈ 𝓝 (pt 0)) : ∀ᶠ x : ℝ in 𝓝 0, φ (realPt x) ∈ Ω := by
  have h1 : Continuous fun x : ℝ => φ (realPt x) :=
    P.chart.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) real_cl
  refine h1.continuousAt.eventually ?_
  have e : φ (realPt 0) = pt 0 := by rw [← P.start]; simp [realPt]
  show ∀ᶠ y in 𝓝 (φ (realPt 0)), _
  rw [e]; exact h

/-- **The two sides of `0` in a chart of a larger domain.** -/
theorem sides {K V : Set Sph} (D : Off R K V) (hK : ∀ s, NA c u s ⊆ K) (hin : ∀ᶠ z in 𝓝[half] (pt 0), φ z ∈ V) {g : SphereMap}
    (hg : Extended g half V) (gp : g pole = pole) :
    ∃ y₀ : ℝ, g (realPt y₀) = pt 0 ∧ ∀ Ω ∈ 𝓝 (pt 0 : Sph),
      (∃ a < y₀, g (realPt a) ∈ Ω ∧ g (realPt a) ≠ pt 0 ∧ g (realPt a) ∈ NA c u .left) ∧
      ∃ b > y₀, g (realPt b) ∈ Ω ∧ g (realPt b) ≠ pt 0 ∧ g (realPt b) ∈ NA c u .right := by
  have hd := P.val_near (dsk_nhds P.rpos)
  have hUh : U ⊆ half := fun p hp => (P.sub hp).1
  have hre : ∀ᶠ x : ℝ in 𝓝 0, φ (realPt x) ∉ V := by
    filter_upwards [hd, P.neg, P.pos] with x h1 h2 h3 h4
    rcases lt_trichotomy x 0 with h | h | h
    · exact D.off h4 (hK _ (P.na_of (h2 h) h1))
    · refine zero_off (D.sub ?_)
      rw [h, show realPt 0 = pt 0 by simp [realPt], P.start] at h4
      exact h4
    · exact D.off h4 (hK _ (P.na_of (h3 h) h1))
  obtain ⟨y₀, e0, δ, hδ, h, -, -, he, hs⟩ := keep hg D.sub P.chart hUh (by rw [gp, P.start]; exact (OnePoint.coe_ne_infty _).symm) hin hre
  refine ⟨y₀, e0.trans P.start, fun Ω hΩ => ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (((P.val_near hΩ).and hd).and (P.neg.and P.pos))
  set η := min ε δ with hη
  have hη0 : 0 < η := lt_min hε hδ
  have hm : ∀ x ∈ Ioo (-η) η, x ∈ ball (0 : ℝ) ε ∧ x ∈ Ioo (-δ) δ := fun x hx => by
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    refine ⟨?_, by constructor <;> linarith [hx.1, hx.2]⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  constructor
  · obtain ⟨x, hx, hn⟩ : ∃ x ∈ Ioo (-η) 0, φ (realPt x) ≠ pt 0 := by
      by_contra k; push Not at k
      exact N77_3Fin.Sup.ext_const P.chart (neg_lt_zero.2 hη0) (pt 0) k
    obtain ⟨m1, m2⟩ := hm x ⟨hx.1, hx.2.trans hη0⟩
    have k := hb x m1
    exact ⟨h x, (hs x m2).2 hx.2, by rw [he x m2]; exact k.1.1, by rw [he x m2]; exact hn, by rw [he x m2]; exact P.na_of (k.2.1 hx.2) k.1.2⟩
  · obtain ⟨x, hx, hn⟩ : ∃ x ∈ Ioo 0 η, φ (realPt x) ≠ pt 0 := by
      by_contra k; push Not at k
      exact N77_3Fin.Sup.ext_const P.chart hη0 (pt 0) k
    obtain ⟨m1, m2⟩ := hm x ⟨(neg_lt_zero.2 hη0).trans hx.1, hx.2⟩
    have k := hb x m1
    exact ⟨h x, (hs x m2).1 hx.1, by rw [he x m2]; exact k.1.1, by rw [he x m2]; exact hn, by rw [he x m2]; exact P.na_of (k.2.2 hx.1) k.1.2⟩

/-- **No path off the domain joins the two near arcs off `0`.** -/
theorem apart {K V : Set Sph} (D : Off R K V) (hK : ∀ s, NA c u s ⊆ K) (hin : ∀ᶠ z in 𝓝[half] (pt 0), φ z ∈ V) {p q : Sph}
    (hp : p ∈ NA c u .left) (hq : q ∈ NA c u .right) (p0 : p ≠ pt 0) (q0 : q ≠ pt 0) : ¬ Jnd V (value p) (value q) := by
  intro j
  obtain ⟨g, hg, gp, -⟩ := D.chart
  obtain ⟨y₀, e0, h⟩ := P.sides D hK hin hg gp
  obtain ⟨⟨a, a1, -, a3, a4⟩, -⟩ := h univ univ_mem
  obtain ⟨-, b, b1, b2, b3, b4⟩ := h {g (realPt a)}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm a3))
  have hd : ∀ s, Disjoint (NA c u s) V := fun s => disjoint_left.2 fun p h1 h2 => D.off h2 (hK s h1)
  obtain ⟨ma, -, j1⟩ := P.along (hd .left) a4 hp a3 p0
  obtain ⟨mb, -, j2⟩ := P.along (hd .right) b4 hq b3 q0
  exact D.no_join hg gp e0 a1 b1 ma mb (Ne.symm b2) (j1.trans (j.trans j2.symm))

end Pln
end IGBlueprint.Lib.N11_4Tfs
