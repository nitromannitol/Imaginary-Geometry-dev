import IGBlueprint.Lib.N11_4LrsExt
import IGBlueprint.Lib.N11_4GeoOne

/-!
# Node 11.4, the room clause for the labels: cells thinner than the ways out of their boxes

`Thin C`: both faces of the box of the cell `C` have a way out (`Way`), further from the model chord than the radius of the discs and the size of the
cell.  `exists_thin`: such cells exist (`N11_4Fam.exists_cell`, with the radius chosen after the box).  `exists_pieces`: as `N11_4Fam.exists_pieces`, for
cells with any condition.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Lrs
open IGBlueprint IGBlueprint.Lib
open N11_4Md N11_4Ar N11_4Ce N11_4Fam
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-- The tube and the arcs of the cell are thinner than the ways out of its box. -/
def Thin {e : End} {L r n1 n2 : ℝ} {μ : Curve} (C : Cell e L r n1 n2 μ) : Prop :=
  ∃ r₁, C.ρ < r₁ ∧ C.η ≤ r₁ ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ Q, Way L C.H σ Q ∧ ∀ q ∈ Q, ∀ m ∈ μ.trace, r₁ ≤ sdist q m

theorem exists_thin {e : End} {L r n1 n2 : ℝ} (hL : 0 < L) (hr : 0 < r) (h1 : 1 ≤ n1)
    (h12 : n1 + 2 ≤ n2) (h2 : n2 ≤ 19) {m : Curve} (hm : Good e L m) (ha : Anchored L m)
    (hh : m.trace ⊆ half) : ∃ C : Cell e L r n1 n2 m, Thin C := by
  obtain ⟨q, ⟨s, hsI, hrun⟩, hw, hqh⟩ := ha
  obtain ⟨z₀, hz₀, hq⟩ := hqh
  have hs : s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hsI.1.lt_of_ne fun h => ?_, hsI.2.lt_of_ne fun h => ?_⟩
    · have h0 : low (-(30 * L)) q := by rw [← hrun, ← h]; exact hm.first
      have h3 := ne_of_high_low hw.1 hw.2
      rcases h0 with h0 | ⟨-, h0⟩
      · exact h3.1 h0
      · rcases hw.1 with h4 | ⟨-, h4⟩
        · exact h3.2 h4
        · linarith
    · have h0 : high (30 * L) q := by rw [← hrun, h]; exact hm.last
      have h3 := ne_of_high_low hw.1 hw.2
      rcases h0 with h0 | ⟨-, h0⟩
      · exact h3.2 h0
      · rcases hw.2 with h4 | ⟨-, h4⟩
        · exact h3.1 h4
        · linarith
  set V : Set Sph := N11_4D.disc q r ∩ ({p | high (-(2 * L / 5)) p} ∩ {p | low (-(L / 10)) p})
    with hVdef
  have hVo : IsOpen V := by
    refine IsOpen.inter ?_ ((N14_1.isOpen_high _).inter (N14_1.isOpen_low _))
    exact isOpen_lt (N15_1.continuous_sdist q) continuous_const
  have hqV : pt z₀ ∈ V := by
    rw [hq]
    refine ⟨?_, ?_, low_mono (by linarith) hw.2⟩
    · change sdist q q < r
      rw [CurveBorel.sdist_self]
      exact hr
    · rcases hw.1 with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, by linarith⟩
  obtain ⟨H, σ, -, hC, hV⟩ := exists_box hm.simple hs hz₀ (hrun.trans hq.symm) hVo hqV
  have hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0 ∧
      level (pt (H z)) < -(L / 10) := by
    intro z hz
    obtain ⟨-, h3, h4⟩ := hV z hz
    have h5 := ne_of_high_low h3 h4
    rcases h3 with h3 | ⟨-, h3⟩
    · exact absurd h3 h5.2
    rcases h4 with h4 | ⟨-, h4⟩
    · exact absurd h4 h5.1
    refine ⟨?_, h5.1, h4⟩
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨r₁, hr₁, ways⟩ := exists_ways hm.simple hh hC hL (fun z hz => ⟨(hlev z hz).1, (hlev z hz).2.1⟩) hm.first hm.last hm.ret4
  obtain ⟨p, ρ, M, K, hρ, hρr, hMK, hp, hph, hdisc, hfol, hord, η, hη, H1, H2⟩ :=
    cell hm.simple hC e hL (fun z hz => ⟨(hlev z hz).1, (hlev z hz).2.1⟩)
      (fun z hz => (hlev z hz).2.2) hm.first hm.ret hm.deep h1 h12 h2 (lt_min hr (half_pos hr₁))
  have hfit : ∀ {d : Curve} {a b : ℝ}, Fit e L (min η r₁) m d a b → Fit e L η m d a b := fun h =>
    ⟨h.simple, h.a0, h.ab, h.b1, h.near.trans_le (min_le_left _ _), h.out⟩
  have hmem : ∀ {c : Curve}, Member e L (min η r₁) m c → Member e L η m c := fun h =>
    ⟨h.simple, h.near.trans_le (min_le_left _ _), h.first, h.last, h.ret4, h.ret7⟩
  refine ⟨{ H := H, p := p, ρ := ρ, M := M, K := K, η := min η r₁, q := q, window := hw
            lev := fun z hz => ⟨(hlev z hz).1, (hlev z hz).2.1⟩, near := fun z hz => (hV z hz).1
            onq := ⟨s, hsI, hrun⟩, chart := ⟨σ, hC⟩, ρ0 := hρ, ρr := hρr.trans (min_le_left _ _), MK := hMK, centre := hph
            disc := hdisc, fol := hfol, ord := hord
            pI := fun i hi => ⟨(hp i hi).1, (hp i hi).2.trans (hC.maps (by constructor <;> norm_num)).2.le⟩
            η0 := lt_min hη hr₁, fit := fun d a b h => H1 d a b (hfit h), arc := fun Λ hΛ x hx => ?_ },
    r₁, (hρr.trans (min_le_right _ _)).trans_lt (half_lt_self hr₁), min_le_right _ _, ways⟩
  obtain ⟨⟨c, α, β, hc, hcΛ, h3⟩, h4⟩ := H2 Λ (fun m' hm' => let ⟨c, e1, h⟩ := hΛ m' hm'; ⟨c, e1, hmem h⟩) x hx
  obtain ⟨c', e1, h⟩ := hΛ _ hcΛ
  exact ⟨⟨c, α, β, ⟨hc.simple, e1 ▸ h.near, hc.first, hc.last, hc.ret4, hc.ret7⟩, hcΛ, h3⟩, h4⟩


/-- Finitely many cells and finitely many small compact pieces of their arcs. -/
theorem exists_pieces {e : End} {L r n1 n2 r' : ℝ} (hr' : 0 < r') {Λ : Set Curve} (hΛ : IsCompact Λ)
    {Φ : ∀ m, Cell e L r n1 n2 m → Prop} (hg : ∀ m ∈ Λ, ∃ C, Φ m C) :
    ∃ (T : Finset Curve) (C : ∀ μ : T, Cell e L r n1 n2 μ.1) (S : T → Finset Curve),
      (∀ μ : T, μ.1 ∈ Λ ∧ Φ μ.1 (C μ)) ∧
      (∀ m ∈ Λ, ∃ μ : T, dist m μ.1 ≤ (C μ).η / 2) ∧
      ∀ μ : T,
        (∀ c ∈ S μ, c ∈ arcs e (C μ).H L (Λ ∩ closedBall μ.1 ((C μ).η / 2))) ∧
        ∀ y ∈ arcs e (C μ).H L (Λ ∩ closedBall μ.1 ((C μ).η / 2)), ∃ c ∈ S μ, dist y c ≤ r' := by
  classical
  set D : ∀ m ∈ Λ, Cell e L r n1 n2 m := fun m hm => (hg m hm).choose with hD
  set η : Curve → ℝ := fun m => if hm : m ∈ Λ then (D m hm).η else 1 with hη
  have hη0 : ∀ m, 0 < η m := by
    intro m
    simp only [hη]
    split_ifs with hm
    · exact (D m hm).η0
    · exact one_pos
  obtain ⟨T, hT, hcov⟩ := hΛ.elim_nhds_subcover (fun m => ball m (η m / 2))
    fun m _ => ball_mem_nhds _ (half_pos (hη0 m))
  have hηD : ∀ μ : T, η μ.1 = (D μ.1 (hT _ μ.2)).η := fun μ => by
    simp only [hη, dite_eq_left (hT _ μ.2)]
  have hK : ∀ μ : T, IsCompact (arcs e (D μ.1 (hT _ μ.2)).H L
      (Λ ∩ closedBall μ.1 ((D μ.1 (hT _ μ.2)).η / 2))) := fun μ =>
    isCompact_arcsOf e _ L (hΛ.inter_right isClosed_closedBall)
  have hnet : ∀ μ : T, ∃ s : Finset Curve, (∀ c ∈ s, c ∈ arcs e (D μ.1 (hT _ μ.2)).H L
        (Λ ∩ closedBall μ.1 ((D μ.1 (hT _ μ.2)).η / 2))) ∧
      arcs e (D μ.1 (hT _ μ.2)).H L (Λ ∩ closedBall μ.1 ((D μ.1 (hT _ μ.2)).η / 2)) ⊆
        ⋃ c ∈ s, ball c r' := fun μ =>
    (hK μ).elim_nhds_subcover (fun c => ball c r') fun c _ => ball_mem_nhds _ hr'
  choose S hS hScov using hnet
  refine ⟨T, fun μ => D μ.1 (hT _ μ.2), S, fun μ => ⟨hT _ μ.2, (hg μ.1 (hT _ μ.2)).choose_spec⟩, fun m hm => ?_, fun μ => ⟨hS μ, ?_⟩⟩
  · obtain ⟨μ, hμ, hmμ⟩ := mem_iUnion₂.1 (hcov hm)
    refine ⟨⟨μ, hμ⟩, ?_⟩
    have h := (mem_ball.1 hmμ).le
    rwa [hηD ⟨μ, hμ⟩] at h
  · intro y hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hScov μ hy)
    exact ⟨c, hc, (mem_ball.1 hyc).le⟩

end IGBlueprint.Lib.N11_4Lrs
