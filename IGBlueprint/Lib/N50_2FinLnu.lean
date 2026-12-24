import IGBlueprint.Lib.N50_2FinRlm
import IGBlueprint.Lib.N57_2FinWrd

/-!
# Node 50.2: the lenses of the past of a host

`Lns d T θ Q`: one scaled lens for each component of the gap of the two walls of the past, with its block on the contour and its critical chord.
The lens of the lower disk is one of them. `lns_ae`: this exists almost surely, with the given clocks of the lower disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N36_2Fin (Two flw vis)
open IGBlueprint.Lib.N48_4Fin (Blk Cho)

/-- The field of a lens of the past. -/
def fldL (d : Host) (l : Lens) : HField := l.lowerField d.k d.u (d.b.actual d.k d.j)

/-- The chord of a lens of the past, and its block. -/
def chdL (d : Host) (l : Lens) : Curve := graphPath d.K (criticalPair d.K) (fldL d l)
def blkL (d : Host) (l : Lens) : Curve := pairedFill d.K (fldL d l)

/-- **The facts of one lens of the past.** -/
structure Lnf (d : Host) (l : Lens) : Prop where
  walls : l.atWalls d.k (d.b.walls d.j) .left
  scaled : l.scaled
  ord : l.orderedBlock d.u (d.c.outward d.u .left)
  low : l.lowerBlock d.u d.c = blkL d l
  joint : jointGraph ((d.K, criticalPair d.K), fldL d l) = chdL d l
  chart : ChordChart (l.chartAt d.u) (onSphere (l.window d.u)) (translate d.u (expPacked l.entry)) (translate d.u (expPacked l.exit))

/-- **The lenses of the past.** -/
structure Lns (d : Host) (T : Set Lens) (θ : Lens → unitInterval → ℝ) (Q : Lens → ℝ → ℝ) : Prop where
  lnu : Lnu d.c d.u (wA d) (wP d) T (chdL d) (blkL d) θ Q
  mem : d.V ∈ T
  fact : ∀ l ∈ T, Lnf d l

theorem joint_ae {K : ℝ} (hK : narrow K) : ∀ᵐ g ∂(criticalPair K).field K,
    jointGraph ((K, criticalPair K), g) = graphPath K (criticalPair K) g := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw := (N57_2Fin.crit_legal hK).1
  have h := (N15_6.fieldGraph_graphPath hK0 hw).2
  rw [← N57_2Fin.paired_graph hK0 hw] at h
  exact (ae_of_ae_map ((N47_2FinLaw.meas_joint _).prodMk measurable_id).aemeasurable h).mono fun g hg => hg.symm

/-- What is needed of the field of a lens. -/
def Gfl (K : ℝ) (g : HField) : Prop := (∃ Q, Cho (pairedFill K g) (graphPath K (criticalPair K) g) Q) ∧
  N48_4Fin.Chd (graphPath K (criticalPair K) g) ∧ jointGraph ((K, criticalPair K), g) = graphPath K (criticalPair K) g

theorem gfl_ae (A : Inp) {K : ℝ} (hK : narrow K) : ∀ᵐ g ∂(criticalPair K).field K, Gfl K g := by
  have hK0 : 0 < K := by linarith [hK.1]
  filter_upwards [cho_ae A hK, N9_4Fin.ae_field hK0 (N3_2.ordered_adj (crit K) (crit K)) (N38_4Fin.critical_facts hK), joint_ae hK] with g h1 h2 h3
  exact ⟨h1, N48_4Fin.chd_of_facts h2, h3⟩

/-- **The lenses of one host.** -/
theorem lns_det {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} (M : Mk d q L R a b) (h2K : 2 < d.k) (S : Site d)
    (hP : ∀ l : Lens, l.atWalls d.k (d.b.walls d.j) .left → l.scaled → l.lowerBlock d.u d.c = blkL d l)
    (hG : ∀ l : Lens, l.atWalls d.k (d.b.walls d.j) .left → l.scaled → Gfl d.K (fldL d l)) {Q₀ : ℝ → ℝ} {θ₀ : unitInterval → ℝ} (B : Blo d Q₀ θ₀) :
    ∃ T θ Q, Lns d T θ Q ∧ θ d.V = θ₀ ∧ Q d.V = Q₀ := by
  have DV : d.c.onDisks d.k (d.b.walls d.j) d.u .left := by
    have := M.geo.many h2K b .left
    rw [M.wu, M.u] at this; exact this
  obtain ⟨E, E', W, F, hE, hE'⟩ := M.geo.world
  have hu : d.u ∈ range q := M.u ▸ mem_range_self b
  have hm : ∀ t, d.c.η t = d.u ↔ t = d.c.through d.u := fun t => ⟨F.once _ hu t, fun h => h ▸ F.thru.val _ hu⟩
  -- a lens for each component
  have pick : ∀ U : {U : Set ℂ // IsComp ((wA d).gapRegion (wP d)) U}, ∃ l : Lens, l.atWalls d.k (d.b.walls d.j) .left ∧ l.scaled ∧
      points l.dom = U.1 ∧ (points d.V.dom = U.1 → l = d.V) := by
    rintro ⟨U, x, hx, rfl⟩
    by_cases hV : points d.V.dom = connectedComponentIn ((wA d).gapRegion (wP d)) x
    · exact ⟨d.V, S.walls, S.scaled, hV, fun _ => rfl⟩
    · obtain ⟨l, h1, h2, h3⟩ := DV.2.1 _ ⟨_, DV.1.mapsTo hx, rfl⟩
      refine ⟨l, h1, h2, ?_, fun h => absurd h hV⟩
      have h4 : Complex.exp x + d.u ∈ points (l.window d.u) := by rw [h3]; exact mem_connectedComponentIn (DV.1.mapsTo hx)
      rw [N34_5FinPrj.points_window] at h4
      obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h4
      obtain ⟨v, hv, ev⟩ := h1.1.2.1
      have hy' : y ∈ (wA d).gapRegion (wP d) := by rw [ev] at hy; exact connectedComponentIn_subset _ _ hy
      have : y = x := DV.1.injOn hy' hx e
      subst this
      have ev : points l.dom = connectedComponentIn ((wA d).gapRegion (wP d)) v := ev
      rw [ev] at hy ⊢
      exact (connectedComponentIn_eq hy)
  choose f hf1 hf2 hf3 hf4 using pick
  have hT : ∀ l ∈ range f, l.atWalls d.k (d.b.walls d.j) .left ∧ l.scaled := by rintro _ ⟨U, rfl⟩; exact ⟨hf1 U, hf2 U⟩
  have key : ∀ l : Lens, ∃ (θ : unitInterval → ℝ) (Q : ℝ → ℝ), (l = d.V → θ = θ₀ ∧ Q = Q₀) ∧ (l ∈ range f →
      Blk (trc d.c d.u) (l.chartAt 0 ∘ exchange) (Complex.exp '' points l.dom) (blkL d l) θ ∧ Cho (blkL d l) (chdL d l) Q) := fun l => by
    have ew : points (l.window 0) = Complex.exp '' points l.dom := by
      rw [N34_5FinPrj.points_window]
      show (fun x => x + 0) '' (Complex.exp '' points l.dom) = _
      simp
    by_cases hl : l = d.V
    · subst hl
      exact ⟨θ₀, Q₀, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨ew ▸ B.blk, B.cho⟩⟩
    · by_cases hT' : l ∈ range f
      · obtain ⟨h1, h2⟩ := hT l hT'
        obtain ⟨g1, g2, g3, g4⟩ := DV.2.2 _ h1
        obtain ⟨θ, hθ⟩ := exists_blk_at F.area hm h1.1.1 g1 (ext_zero g2.1) g2.1 g4
        obtain ⟨Q, hQ⟩ := (hG l h1 h2).1
        rw [ew, hP l h1 h2] at hθ
        exact ⟨θ, Q, fun h => absurd h hl, fun _ => ⟨hθ, hQ⟩⟩
      · exact ⟨θ₀, Q₀, fun _ => ⟨rfl, rfl⟩, fun h => absurd h hT'⟩
  choose θ Q hkV hk using key
  have hVd : IsComp ((wA d).gapRegion (wP d)) (points d.V.dom) := S.walls.1.2.1
  refine ⟨range f, θ, Q, ⟨⟨fun l hl => (hT l hl).1.1, fun l hl => ⟨f ⟨_, hl.2.1⟩, ⟨_, rfl⟩, hf3 _⟩, ?_, fun l hl => (DV.2.2 _ (hT l hl).1).1,
    fun l hl => (hk l hl).1, fun l hl => (hk l hl).2, fun l hl => (hG l (hT l hl).1 (hT l hl).2).2.1⟩, ⟨⟨_, hVd⟩, hf4 _ rfl⟩, fun l hl => ?_⟩,
    (hkV _ rfl).1, (hkV _ rfl).2⟩
  · rintro _ ⟨U, rfl⟩ _ ⟨U', rfl⟩ e
    rw [hf3 U, hf3 U'] at e
    rw [Subtype.ext e]
  · obtain ⟨h1, h2⟩ := hT l hl
    obtain ⟨g1, g2, g3, g4⟩ := DV.2.2 _ h1
    exact ⟨h1, h2, g4, hP l h1 h2, (hG l h1 h2).2.2, g2⟩

/-- **The lenses of a host**, almost surely. -/
theorem lns_ae (A : Inp) : Every fun d => ∀ Q₀ θ₀, Blo d Q₀ θ₀ → ∃ T θ Q, Lns d T θ Q ∧ θ d.V = θ₀ ∧ Q d.V = Q₀ := by
  intro K z L R hK hR
  filter_upwards [mk_ae A K z L R hK hR, siteStep A K z L R hK hR,
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) (gfl_ae A hK),
    ae_all_iff.2 fun j => N48_1Fin.past_ae A.h344 hK (N48_3Fin.fill_dev hK.1 A.h362).cont (hR.two j)] with h hM hS hG hP i j hc Q₀ θ₀ B
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  obtain ⟨N, -, -, -, -, H⟩ := (hP j).lens hK
  exact lns_det M (N48_1Fin.dual_wide hK) (hS i j hc) (fun l h1 h2 => (H l h1 h2).2.2) (hG j) B

end IGBlueprint.Lib.N50_2Fin
