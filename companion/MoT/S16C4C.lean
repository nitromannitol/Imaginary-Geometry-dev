import MoT.S16C4B
import MoT.Sk16Def
import MoT.S08DA
import MoT.S13C0

/-!
# Piece 16.C4, part C: the incidences for a curve clocked by a line (no probability)

`Clocked.geometry`: if the curve runs along a line below its translate and points visited once are dense in time, every list of the pieces of the slit
plane has the geometry `Sk16.SlitGeometry`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc
open scoped Real

namespace MoT.S16C4

open IGBlueprint.Lib.N29_5Fin (Cell lineArc lt Below Icc_cases lineArc_zero lineArc_one lineArc_mid lineArc_mem lineArc_injOn lineArc_continuousOn lt_strictMono continuousOn_lt contact_lt_iff contact_le_iff pk_injective exp_eq_deck)
open IGBlueprint.Lib.N29_1 (ProperLine)
open MoT.S13C0 (OnceDense)

theorem deck_one (z : ℂ) : deck 1 z = z + 2 * π * Complex.I := S08D.deck_one z

theorem deck_nat (n : ℕ) (z : ℂ) : deck (n : ℤ) z = z + n * (2 * π * Complex.I) := by
  simp only [IGBlueprint.deck, fullTurn]; push_cast; ring

theorem entry {γ : ℝ} {q : Dec ⊤ 1} {d : CutData} (hd : IsSlitCut γ q d) {m : ℕ} (hm : (d.out m).isSome) :
    d.idx m = 0 ∧ IsPiece planeRegion (slitWalls fun _ => q.2 0) (d.piece m) := by
  obtain ⟨⟨l', g⟩, h1⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h, c, h2, h3, -⟩ := hd.1 m l' g h1
  obtain ⟨h4, h5⟩ := S13C0.single_eq h2
  have h6 : q.2 = c := congrArg Prod.snd h5
  subst h6
  exact ⟨h4, h3⟩

theorem lab_lt {γ : ℝ} {q : Dec ⊤ 1} {d : CutData} (hd : IsSlitCut γ q d) {m m' : ℕ} (hm : (d.out m).isSome) (hm' : (d.out m').isSome) :
    lab d.out m < lab d.out m' ↔ (d.piece m).a .left < (d.piece m').a .left := by
  rw [hd.2.2.2 m m' hm hm', (entry hd hm).1, (entry hd hm').1]
  simp

/-- Two cells are ordered by the times of their openings, on both walls. -/
theorem cell_order {L : ℝ → ℂ} (hL : ProperLine L) (hB : Below L (deck 1 ∘ L)) {s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' : ℝ}
    (C : Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁) (C' : Cell L (deck 1 ∘ L) s₀' s₁' t₀' t₁') (h : t₀ < t₀') : s₁ ≤ s₀' ∧ t₁ ≤ t₀' := by
  have hg := N29_2.properLine_deck hL 1
  have h1 := (contact_lt_iff hL hg hB C.s0I C.t0I C'.s0I C'.t0I C.opening C'.opening).2 h
  have h2 : s₁ ≤ s₀' := not_lt.1 fun h3 => C.free s₀' ⟨h1, h3⟩ t₀' C'.t0I C'.opening
  exact ⟨h2, (contact_le_iff hL hg hB C.s1I C.t1I C'.s0I C'.t0I C.closing C'.opening).1 h2⟩

/-- Cells with the same opening on the upper wall are the same. -/
theorem cell_eq {L : ℝ → ℂ} (hL : ProperLine L) {s₀ s₁ t₀ t₁ s₀' s₁' t₁' : ℝ}
    (C : Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁) (C' : Cell L (deck 1 ∘ L) s₀' s₁' t₀ t₁') : s₀ = s₀' ∧ s₁ = s₁' ∧ t₁ = t₁' := by
  have hg := N29_2.properLine_deck hL 1
  have h0 : s₀ = s₀' := lineArc_injOn hL C.s0I C'.s0I (C.opening.trans C'.opening.symm)
  subst h0
  have h1 : s₁ = s₁' := by
    rcases lt_trichotomy s₁ s₁' with h | h | h
    · exact absurd C.closing (C'.free s₁ ⟨C.slt, h⟩ t₁ C.t1I)
    · exact h
    · exact absurd C'.closing (C.free s₁' ⟨C'.slt, h⟩ t₁' C'.t1I)
  subst h1
  exact ⟨rfl, rfl, lineArc_injOn hg C.t1I C'.t1I (C.closing.symm.trans C'.closing)⟩

/-- The contacts of the line with its translate, as pairs (time on the translate, time on the line), with the two ends. -/
def meets (L : ℝ → ℂ) : Set (ℝ × ℝ) := {x | x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ lineArc L x.2 = lineArc (deck 1 ∘ L) x.1}

/-- The ends of the cells. -/
def cellEnds (L : ℝ → ℂ) : Set (ℝ × ℝ) := {x | ∃ s₀ s₁ t₀ t₁, Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁ ∧ (x = (t₀, s₀) ∨ x = (t₁, s₁))}

theorem cellEnds_sub (L : ℝ → ℂ) : cellEnds L ⊆ meets L := by
  rintro x ⟨s₀, s₁, t₀, t₁, C, rfl | rfl⟩
  · exact ⟨⟨C.t0I, C.s0I⟩, C.opening⟩
  · exact ⟨⟨C.t1I, C.s1I⟩, C.closing⟩

theorem isCompact_meets {L : ℝ → ℂ} (hL : ProperLine L) : IsCompact (meets L) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have h1 : ContinuousOn (fun x : ℝ × ℝ => lineArc L x.2 - lineArc (deck 1 ∘ L) x.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((lineArc_continuousOn hL).comp continuousOn_snd fun x hx => hx.2).sub
      ((lineArc_continuousOn (N29_2.properLine_deck hL 1)).comp continuousOn_fst fun x hx => hx.1)
  have h2 := h1.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := (0 : ℂ)))
  refine hK.of_isClosed_subset (t := meets L) ?_ fun x hx => hx.1
  convert h2 using 1
  ext x
  exact and_congr_right fun _ => sub_eq_zero.symm

namespace Clocked
variable {L : ℝ → ℂ} {c : Curve} {θ : ℝ → ℝ} (K : Clocked L c θ)
include K

theorem theta_inj {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (h : θ s = θ t) : s = t := K.mono.injOn hs ht h

theorem mem_Ioo_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : θ s ∈ Ioo (0 : ℝ) 1 ↔ s ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun h => ?_, K.mem_Ioo⟩
  rcases Icc_cases hs with rfl | rfl | h1
  · rw [K.zero] at h; exact absurd h.1 (lt_irrefl _)
  · rw [K.one] at h; exact absurd h.2 (lt_irrefl _)
  · exact h1

/-- **Every component of the slit region is a piece.** -/
theorem comp_piece {U : Region} (hU : IsComp (planeRegion \ (c.trace ∪ c.trace)) U) :
    ∃ p, IsPiece planeRegion (slitWalls fun _ => c) p ∧ p.U = U := by
  obtain ⟨s₀, s₁, t₀, t₁, C, rfl⟩ := K.exists_cell hU
  obtain ⟨p, hp, h, -⟩ := K.exists_piece C
  exact ⟨p, hp, h⟩

/-- **The times of a piece** are those of its cell. -/
theorem times (hc : OnceDense c) {p : Piece} (hp : IsPiece planeRegion (slitWalls fun _ => c) p) {s₀ s₁ t₀ t₁ : ℝ}
    (C : Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁) (hU : p.U = cellDom L s₀ s₁ t₀ t₁) :
    p.a .right = θ s₀ ∧ p.b .right = θ s₁ ∧ p.a .left = θ t₀ ∧ p.b .left = θ t₁ := by
  obtain ⟨p', hp', h0, h1, h2, h3, h4⟩ := K.exists_piece C
  obtain ⟨-, -, -, -, -, ha, hb⟩ := S13C0.determined (S13C0.goodWalls_slit (c := fun _ => c) hc) hp hp' (hU.trans h0.symm)
    (by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h)
  rw [ha, hb]; exact ⟨h1, h2, h3, h4⟩

/-- At a time of a point visited once there is no contact. -/
theorem once_free (hc : OnceDense c) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hlt : s < s') :
    ∃ r ∈ Ioo s s', ∀ t ∈ Icc (0 : ℝ) 1, lineArc L r ≠ lineArc (deck 1 ∘ L) t := by
  obtain ⟨u, hu, hu'⟩ := hc _ _ (K.mem_Icc hs).1 (K.mono hs hs' hlt) (K.mem_Icc hs').2
  rw [← K.image_Ioo hs hs' hlt] at hu
  obtain ⟨r, hr, rfl⟩ := hu
  have hrI : r ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt hr.1, hr.2.trans_le hs'.2⟩
  refine ⟨r, hr, fun t ht he => ?_⟩
  have h1 : c.run (θ t) = c.run (θ r) := by
    rw [K.run t ht, K.run r (Ioo_subset_Icc_self hrI), he, proj_deck ht]
  have h2 : t = r := K.theta_inj ht (Ioo_subset_Icc_self hrI) (hu' _ (K.mem_Icc ht) h1)
  subst h2
  rw [lineArc_mid hrI, lineArc_mid hrI] at he
  exact S08C.deck_one_ne _ (pk_injective he)

/-- **Each contact is a limit of ends of cells.** -/
theorem meets_closure (hc : OnceDense c) {t s : ℝ} (hx : (t, s) ∈ meets L) (hs1 : s < 1) : (t, s) ∈ closure (cellEnds L) := by
  have hKc := isCompact_meets K.line
  have hsub : closure (cellEnds L) ⊆ meets L := closure_minimal (cellEnds_sub L) hKc.isClosed
  have hcc : IsCompact (closure (cellEnds L)) := hKc.of_isClosed_subset isClosed_closure hsub
  have hA : IsCompact (Prod.snd '' meets L) := hKc.image continuous_snd
  have hsI : s ∈ Icc (0 : ℝ) 1 := hx.1.2
  have h1 : s ∈ closure (Prod.snd '' cellEnds L) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hm : min (s + ε) 1 ∈ Icc (0 : ℝ) 1 := ⟨le_min (by linarith [hsI.1]) zero_le_one, min_le_right _ _⟩
    obtain ⟨r, hr, hfree⟩ := K.once_free hc hsI hm (lt_min (by linarith) hs1)
    have hrε : r < s + ε := hr.2.trans_le (min_le_left _ _)
    have hr1 : r < 1 := hr.2.trans_le (min_le_right _ _)
    have hrA : r ∉ Prod.snd '' meets L := by rintro ⟨y, hy, rfl⟩; exact hfree _ hy.1.1 hy.2
    have h1A : (1 : ℝ) ∈ Prod.snd '' meets L :=
      ⟨(1, 1), ⟨⟨right_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩, by simp only [lineArc_one]⟩, rfl⟩
    obtain ⟨s₀, ⟨a1, a2⟩, a3⟩ := (hA.inter_right (isClosed_Icc (a := s) (b := r))).exists_isGreatest ⟨s, ⟨_, hx, rfl⟩, le_rfl, hr.1.le⟩
    obtain ⟨s₁, ⟨b1, b2⟩, b3⟩ := (hA.inter_right (isClosed_Icc (a := r) (b := 1))).exists_isLeast ⟨1, h1A, hr1.le, le_rfl⟩
    have a4 : s₀ < r := lt_of_le_of_ne a2.2 fun h => hrA (h ▸ a1)
    have b4 : r < s₁ := lt_of_le_of_ne b2.1 fun h => hrA (h ▸ b1)
    obtain ⟨⟨t₀, s₀'⟩, a5, a6⟩ := a1
    obtain ⟨⟨t₁, s₁'⟩, b5, b6⟩ := b1
    obtain rfl : s₀ = s₀' := a6.symm
    obtain rfl : s₁ = s₁' := b6.symm
    have hC : Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁ := by
      refine ⟨a5.1.2.1, a4.trans b4, b5.1.2.2, a5.1.1.1, ?_, b5.1.1.2, a5.2, b5.2, fun x hx' y hy he => ?_⟩
      · exact (contact_lt_iff K.line K.line' K.below a5.1.2 a5.1.1 b5.1.2 b5.1.1 a5.2 b5.2).1 (a4.trans b4)
      · have hxA : x ∈ Prod.snd '' meets L :=
          ⟨(y, x), ⟨⟨hy, a5.1.2.1.trans hx'.1.le, hx'.2.le.trans b5.1.2.2⟩, he⟩, rfl⟩
        rcases le_total x r with h | h
        · exact absurd (a3 ⟨hxA, a2.1.trans hx'.1.le, h⟩) (not_le.2 hx'.1)
        · exact absurd (b3 ⟨hxA, h, hx'.2.le.trans b5.1.2.2⟩) (not_le.2 hx'.2)
    refine ⟨s₀, ⟨(t₀, s₀), ⟨s₀, s₁, t₀, t₁, hC, Or.inl rfl⟩, rfl⟩, ?_⟩
    have a6 : s ≤ s₀ := a2.1
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  have h2 : closure (Prod.snd '' cellEnds L) ⊆ Prod.snd '' closure (cellEnds L) :=
    closure_minimal (image_mono subset_closure) (hcc.image continuous_snd).isClosed
  obtain ⟨⟨t', _⟩, h3, rfl⟩ := h2 h1
  have h4 := hsub h3
  have h5 : t' = t := lineArc_injOn K.line' h4.1.1 hx.1.1 (h4.2.symm.trans hx.2)
  rwa [h5] at h3

/-- **All logarithms of the curve** are translates of the line. -/
theorem lift_eq {ℓ : ℝ → ℂ} (h : IsLogLift c ℓ) : ∃ n : ℤ, ∀ s ∈ Ioo (0 : ℝ) 1, ℓ (θ s) = deck n (L (lt s)) := by
  have hx : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ n : ℤ, ℓ (θ s) = deck n (L (lt s)) := fun s hs => by
    refine exp_eq_deck (OnePoint.coe_injective ?_)
    exact (h.2 _ (K.mem_Ioo hs)).symm.trans ((K.run s (Ioo_subset_Icc_self hs)).trans (proj_arc_mid hs))
  choose! n hn using hx
  have hc : ContinuousOn (fun s => (n s : ℝ)) (Ioo 0 1) := by
    have h1 : ContinuousOn (fun s => (ℓ (θ s) - L (lt s)).im / (2 * π)) (Ioo 0 1) :=
      (Complex.continuous_im.comp_continuousOn ((h.1.comp K.cont.continuousOn fun s hs => K.mem_Ioo hs).sub
        (K.line.cont.comp_continuousOn continuousOn_lt))).div_const _
    refine h1.congr fun s hs => ?_
    show (n s : ℝ) = (ℓ (θ s) - L (lt s)).im / (2 * π)
    rw [hn s hs, eq_div_iff Real.two_pi_pos.ne']
    simp [IGBlueprint.deck, fullTurn]; ring
  have hc' : ContinuousOn n (Ioo 0 1) := Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff.2 hc
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨n (1 / 2), fun s hs => ?_⟩
  rw [hn s hs, isPreconnected_Ioo.constant hc' hs hm]

theorem exists_lift : ∃ ℓ, IsLogLift c ℓ := by
  let ρ : ℝ → ℝ := Function.invFunOn θ (Icc 0 1)
  have hρ : ∀ s ∈ Icc (0 : ℝ) 1, ρ (θ s) = s := fun s hs => K.mono.injOn.leftInvOn_invFunOn hs
  have himg : θ '' Icc 0 1 = Icc 0 1 := Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact K.mem_Icc hs) fun t ht => K.surj ht
  have hρc : ContinuousOn ρ (Icc 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨θ '' (t ∩ Icc 0 1), ((isCompact_Icc.inter_left ht).image K.cont).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨s, hs, rfl⟩ := K.surj h2
      exact ⟨⟨s, ⟨by rw [← hρ s hs]; exact h1, hs⟩, rfl⟩, h2⟩
    · rintro ⟨⟨s, ⟨h1, hs⟩, rfl⟩, h2⟩
      exact ⟨by show ρ (θ s) ∈ t; rwa [hρ s hs], h2⟩
  have hmap : MapsTo ρ (Ioo 0 1) (Ioo 0 1) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := K.surj' ht
    rwa [hρ s (Ioo_subset_Icc_self hs)]
  refine ⟨fun t => L (lt (ρ t)), K.line.cont.comp_continuousOn (continuousOn_lt.comp (hρc.mono Ioo_subset_Icc_self) hmap), fun t ht => ?_⟩
  obtain ⟨s, hs, rfl⟩ := K.surj' ht
  show _ = pt (Complex.exp (L (lt (ρ (θ s)))))
  rw [K.run s (Ioo_subset_Icc_self hs), proj_arc_mid hs, hρ s (Ioo_subset_Icc_self hs)]

/-- The contacts of adjacent lifts in the clock of the curve. -/
theorem contacts_iff {ℓ : ℝ → ℂ} (h : IsLogLift c ℓ) {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (θ t, θ s) ∈ liftContacts ℓ ↔ (t, s) ∈ meets L := by
  obtain ⟨n, hn⟩ := K.lift_eq h
  have e1 : (θ t, θ s) ∈ liftContacts ℓ ↔ ℓ (θ s) = ℓ (θ t) + 2 * π * Complex.I :=
    ⟨fun h => h.2.2, fun h => ⟨K.mem_Ioo ht, K.mem_Ioo hs, h⟩⟩
  have e2 : (t, s) ∈ meets L ↔ lineArc L s = lineArc (deck 1 ∘ L) t :=
    ⟨fun h => h.2, fun h => ⟨⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hs⟩, h⟩⟩
  rw [e1, e2, lineArc_mid ht, lineArc_mid hs, pk_injective.eq_iff, hn s hs, hn t ht, Function.comp_apply, deck_one]
  simp only [IGBlueprint.deck]
  constructor <;> intro h1 <;> linear_combination h1

/-- **The incidences.** -/
theorem geometry (hc : OnceDense c) {γ : ℝ} {q : Dec ⊤ 1} (hq : q.2 0 = c) {d : CutData} (hd : IsSlitCut γ q d) : Sk16.SlitGeometry c d := by
  subst hq
  have hcell : ∀ m, (d.out m).isSome → ∃ s₀ s₁ t₀ t₁, Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁ ∧ (d.piece m).U = cellDom L s₀ s₁ t₀ t₁ ∧
      (d.piece m).a .right = θ s₀ ∧ (d.piece m).b .right = θ s₁ ∧ (d.piece m).a .left = θ t₀ ∧ (d.piece m).b .left = θ t₁ := fun m hm => by
    have hp := (entry hd hm).2
    obtain ⟨s₀, s₁, t₀, t₁, C, hU⟩ := K.exists_cell hp.1
    exact ⟨s₀, s₁, t₀, t₁, C, hU, K.times hc hp C hU⟩
  -- each piece is in the list
  have hall : ∀ p, IsPiece planeRegion (slitWalls fun _ => q.2 0) p → ∃ m, (d.out m).isSome ∧ (d.piece m).U = p.U := fun p hp => by
    obtain ⟨m, h1, -, h2⟩ := hd.2.2.1 0 0 q.1 q.2 rfl p hp
    exact ⟨m, h1, h2⟩
  have huniq : ∀ m m', (d.out m).isSome → (d.out m').isSome → (d.piece m).U = (d.piece m').U → m = m' := fun m m' hm hm' h =>
    hd.2.1 m m' hm hm' ((entry hd hm).1.trans (entry hd hm').1.symm) h
  have hpinch : ∀ x ∈ cellEnds L, (θ x.1, θ x.2) ∈ pinchPairs d := by
    rintro x ⟨s₀, s₁, t₀, t₁, C, hx⟩
    obtain ⟨p, hp, hU, -⟩ := K.exists_piece C
    obtain ⟨m, hm, hm'⟩ := hall p hp
    obtain ⟨h1, h2, h3, h4⟩ := K.times hc (entry hd hm).2 C (hm'.trans hU)
    refine ⟨m, hm, ?_⟩
    rcases hx with rfl | rfl
    · left; rw [h1, h3]
    · right; rw [h2, h4]
  refine ⟨?_, hc, ?_, ?_, ?_, K.exists_lift, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := K.surj ht
    rw [K.run s hs]
    rcases Icc_cases hs with rfl | rfl | h
    · rw [lineArc_zero, proj_neg, K.zero]
      exact ⟨iff_of_true rfl rfl, iff_of_false (OnePoint.coe_ne_infty _) zero_ne_one⟩
    · rw [lineArc_one, proj_one, K.one]
      exact ⟨iff_of_false (OnePoint.infty_ne_coe _) one_ne_zero, iff_of_true rfl rfl⟩
    · rw [proj_arc_mid h]
      have h1 := K.mem_Ioo h
      exact ⟨iff_of_false (fun h2 => Complex.exp_ne_zero _ (OnePoint.coe_injective h2)) h1.1.ne',
        iff_of_false (OnePoint.coe_ne_infty _) h1.2.ne⟩
  · intro U hU
    have e : ((q.2 0).trace)ᶜ = planeRegion \ ((q.2 0).trace ∪ (q.2 0).trace) := by
      ext x
      rw [union_self]
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      induction x using OnePoint.rec with
      | infty => exact absurd K.pole_trace h
      | coe z => exact ⟨z, trivial, rfl⟩
    rw [e] at hU
    obtain ⟨p, hp, rfl⟩ := K.comp_piece hU
    obtain ⟨m, hm, hm'⟩ := hall p hp
    exact ⟨m, ⟨hm, hm'⟩, fun m' h => huniq _ _ h.1 hm (h.2.trans hm'.symm)⟩
  · intro m m' hm hm' h
    obtain ⟨s₀, s₁, t₀, t₁, C, -, h1, h2, h3, h4⟩ := hcell m hm
    obtain ⟨s₀', s₁', t₀', t₁', C', -, h1', h2', h3', h4'⟩ := hcell m' hm'
    rw [lab_lt hd hm hm', h3, h3', K.mono.lt_iff_lt C.t0I C'.t0I] at h
    obtain ⟨h5, h6⟩ := cell_order K.line K.below C C' h
    rintro (_ | _)
    · rw [h4, h3']; exact K.mono.monotoneOn C.t1I C'.t0I h6
    · rw [h2, h1']; exact K.mono.monotoneOn C.s1I C'.s0I h5
  · intro m m' hm hm' h
    obtain ⟨s₀, s₁, t₀, t₁, C, hU, h1, h2, h3, h4⟩ := hcell m hm
    obtain ⟨s₀', s₁', t₀', t₁', C', hU', h1', h2', h3', h4'⟩ := hcell m' hm'
    have e1 := (lab_lt hd hm hm').not.1 (not_lt.2 h.ge)
    have e2 := (lab_lt hd hm' hm).not.1 (not_lt.2 h.le)
    have e3 : t₀ = t₀' := K.theta_inj C.t0I C'.t0I (by rw [← h3, ← h3']; exact le_antisymm (not_lt.1 e2) (not_lt.1 e1))
    subst e3
    obtain ⟨rfl, rfl, rfl⟩ := cell_eq K.line C C'
    exact huniq _ _ hm hm' (hU.trans hU'.symm)
  · intro ℓ hℓ t ht t' ht' he
    obtain ⟨n, hn⟩ := K.lift_eq hℓ
    obtain ⟨s, hs, rfl⟩ := K.surj' ht
    obtain ⟨s', hs', rfl⟩ := K.surj' ht'
    rw [hn s hs, hn s' hs'] at he
    exact congrArg θ (lt_strictMono.injOn hs hs' (K.line.inj (S08C.deck_inj he)))
  · intro ℓ hℓ
    apply Subset.antisymm
    · rintro ⟨x, y⟩ hx
      refine ⟨⟨hx.1, hx.2.1⟩, ?_⟩
      obtain ⟨t, ht, rfl⟩ := K.surj' hx.1
      obtain ⟨s, hs, rfl⟩ := K.surj' hx.2.1
      have h1 := K.meets_closure hc ((K.contacts_iff hℓ ht hs).1 hx) hs.2
      exact map_mem_closure (f := fun x : ℝ × ℝ => (θ x.1, θ x.2)) ((K.cont.comp continuous_fst).prodMk (K.cont.comp continuous_snd)) h1 hpinch
    · rintro ⟨x, y⟩ ⟨hx, hcl⟩
      have h1 : closure (pinchPairs d) ⊆ (fun x : ℝ × ℝ => (θ x.1, θ x.2)) '' meets L := by
        refine closure_minimal ?_ ((isCompact_meets K.line).image ((K.cont.comp continuous_fst).prodMk (K.cont.comp continuous_snd))).isClosed
        rintro z ⟨m, hm, hz⟩
        obtain ⟨s₀, s₁, t₀, t₁, C, -, h1, h2, h3, h4⟩ := hcell m hm
        rcases hz with rfl | rfl
        · exact ⟨(t₀, s₀), ⟨⟨C.t0I, C.s0I⟩, C.opening⟩, by rw [h1, h3]⟩
        · exact ⟨(t₁, s₁), ⟨⟨C.t1I, C.s1I⟩, C.closing⟩, by rw [h2, h4]⟩
      obtain ⟨⟨t, s⟩, h2, h3⟩ := h1 hcl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact (K.contacts_iff hℓ ((K.mem_Ioo_iff h2.1.1).1 hx.1) ((K.mem_Ioo_iff h2.1.2).1 hx.2)).2 h2
  · intro ℓ hℓ t ht t' ht' n he j hj
    obtain ⟨k, hk⟩ := K.lift_eq hℓ
    obtain ⟨s, hs, rfl⟩ := K.surj' ht
    obtain ⟨s', hs', rfl⟩ := K.surj' ht'
    rw [hk s hs, hk s' hs'] at he
    have h1 : L (lt s') = IGBlueprint.deck (n : ℤ) (L (lt s)) := by
      rw [deck_nat]; simp only [IGBlueprint.deck] at he; linear_combination he
    obtain ⟨x, hx⟩ := S08C.middle K.line K.below (i := ((n - j : ℕ) : ℤ)) (Int.natCast_nonneg _) (by exact_mod_cast Nat.sub_le n j) h1
    obtain ⟨r, hr, rfl⟩ := N29_5Fin.exists_lt x
    refine ⟨θ r, K.mem_Ioo hr, ?_⟩
    rw [hk r hr, hk s hs]
    rw [h1, deck_nat, deck_nat, Nat.cast_sub hj] at hx
    simp only [IGBlueprint.deck]
    linear_combination hx

end Clocked

end MoT.S16C4
