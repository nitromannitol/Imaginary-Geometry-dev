import IGBlueprint.Lib.N47_3FinNec
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N43_4FinRay
import IGBlueprint.Lib.N43_4FinCrv
import IGBlueprint.Lib.N47_2FinPieRay

/-!
# Node 47.3, `JoinStep`: a ray of the half-plane which passes close to `o` joins the ray from `o`

`tail_half`: almost surely, for every neighbourhood `V` of the interior point `o` there is a neighbourhood `N` such that each of countably many rays
of the same angle which is in `N` at some time joins the ray from `o` before it leaves `V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.Lib.N43_4Fin (Joins Same)

local notation "𝕀" => unitInterval

/-- Two curves which have a common interior point go on together. -/
def Rule (X Y : Curve) : Prop := ∀ p ∈ 𝕀, ∀ q ∈ 𝕀, X.run p = Y.run q → X.run p ∈ half → Joins X p Y q

theorem Rule.self {X : Curve} (h : X.Simple) : Rule X X := fun p hp q hq e _ => by
  rw [h hp hq e]; exact ⟨rfl, rfl⟩

/-- **Three curves**: `A` and `X` both meet `B` in the half-plane; then `X` joins `A`, on the first part of `B`. -/
theorem join_three {X A B : Curve} (hX : X.Simple) (hA : A.Simple) (hB : B.Simple) (J₁ : Rule X B) (J₂ : Rule A B)
    {a a₂ s t₃ : ℝ} (ha : a ∈ 𝕀) (ha₂ : a₂ ∈ 𝕀) (hs : s ∈ 𝕀) (ht₃ : t₃ ∈ 𝕀) (e1 : A.run a = B.run a₂) (h1 : A.run a ∈ half)
    (e2 : X.run s = B.run t₃) (h2 : X.run s ∈ half) :
    ∃ t ∈ Icc a 1, ∃ s' ∈ Icc s 1, Joins X s' A t ∧ A.run '' Icc a t ⊆ B.run '' Icc 0 (max a₂ t₃) ∧
      X.run '' Icc s s' ⊆ B.run '' Icc 0 (max a₂ t₃) := by
  have j1 := J₁ s hs t₃ ht₃ e2 h2
  have j2 := J₂ a ha a₂ ha₂ e1 h1
  -- a curve which has joined `B` stays on the first part of `B` up to the next joint
  have key : ∀ {Y : Curve}, Y.Simple → ∀ {y y₂ c t : ℝ}, y ∈ 𝕀 → y₂ ∈ 𝕀 → c ∈ 𝕀 → Joins Y y B y₂ → t ∈ Icc y 1 → Y.run t = B.run c →
      Y.run '' Icc y t ⊆ B.run '' Icc 0 c := fun {Y} hY {y y₂ c t} hy hy₂ hc hj ht hc' => by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, h4, -⟩ := Same.sub hj hY hB hy.1 hy.2 le_rfl hy₂.1 hy₂.2 le_rfl (t := x) ⟨hx.1, hx.2.trans ht.2⟩
    refine ⟨z, ⟨hy₂.1.trans hz.1, ?_⟩, h4.1.symm⟩
    obtain ⟨t₄, ht₄, h5⟩ : B.run c ∈ B.run '' Icc z 1 := h4.2 ▸ ⟨t, ⟨hx.2, ht.2⟩, hc'⟩
    rw [← hB ⟨(hy₂.1.trans hz.1).trans ht₄.1, ht₄.2⟩ hc h5]; exact ht₄.1
  rcases le_total a₂ t₃ with h | h
  · obtain ⟨t, ht, h3, -⟩ := (Same.symm j2).sub hB hA ha₂.1 ha₂.2 le_rfl ha.1 ha.2 le_rfl (t := t₃) ⟨h, ht₃.2⟩
    rw [max_eq_right h]
    exact ⟨t, ht, s, ⟨le_rfl, hs.2⟩, Same.trans j1 h3, key hA ha ha₂ ht₃ j2 ht h3.1.symm, key hX hs ht₃ ht₃ j1 ⟨le_rfl, hs.2⟩ e2⟩
  · obtain ⟨s', hs', h3, -⟩ := (Same.symm j1).sub hB hX ht₃.1 ht₃.2 le_rfl hs.1 hs.2 le_rfl (t := a₂) ⟨h, ha₂.2⟩
    rw [max_eq_left h]
    exact ⟨a, ⟨le_rfl, ha.2⟩, s', hs', Same.trans (Same.symm h3) (Same.symm j2), key hA ha ha₂ ha₂ j2 ⟨le_rfl, ha.2⟩ e1, key hX hs ht₃ ha₂ j1 hs' h3.1.symm⟩

variable {k θ : ℝ} {b : Steps} {o : ℂ}

/-- What is used of one ray and its codes. -/
structure Rayed (k θ : ℝ) (b : Steps) (g : HField) (y : ℂ) : Prop where
  simple : (halfPath k θ b y g).Simple
  start : (halfPath k θ b y g).run 0 = pt y
  open_sub : ∀ t ∈ Ico (0 : ℝ) 1, (halfPath k θ b y g).run t ∈ half
  code : ∀ l, y ∈ points (ratW (points hWin) l).1 →
    (codeO (sd k) y (θ * (sd k).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 g)).Prefix
      (halfPath k θ b y g) ∧
    (codeO (sd k) y (θ * (sd k).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 g)).finish ∉
      pt '' points (ratW (points hWin) l).1 ∧
    (codeO (sd k) y (θ * (sd k).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 g)).trace ⊆
      pt '' closure (points (ratW (points hWin) l).1)

theorem ae_rayed (hk : 0 < k) (hk2 : k ≤ 2) (hb : b.valid) {y : ℂ} (hy : y ∈ H) : ∀ᵐ g ∂b.law, Rayed k θ b g y := by
  have hf : flowing k := ⟨hk, by linarith⟩
  have hgood := N26_1Fin.flow_good k hf
  have hv := N43_2Fin.version (θ := θ) hf hb hy
  have hw := ratW_basis (points hWin)
  have h1 : ∀ᵐ g ∂b.law, ∀ l, y ∈ points (ratW (points hWin) l).1 → Reads hWin y (halfRay k θ b y g) (ratW (points hWin) l).1
      (codeO (sd k) y (θ * (sd k).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 g)) := by
    refine ae_all_iff.2 fun l => ?_
    by_cases hl : y ∈ points (ratW (points hWin) l).1
    · have hp := hw.pair l
      exact (code_sample hgood (N47_2Fin.Pie.planeVersion hf) (half_fits hb) hv.2 hl hp.c1 hp.c2 hp.ins (hp.inside subset_rfl)).mono
        fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h hl
  filter_upwards [h1, ae_rg_one hgood (half_fits hb) hv.2, N43_4Fin.ae_rep (θ := θ) hf (by linarith) hb hy, N43_4Fin.rayStep k θ b y hk hk2 hb hy]
    with g g1 g2 g3 r
  obtain ⟨-, g3⟩ := g3
  obtain ⟨r1, r2, r3, -⟩ := r
  refine ⟨r1, r2, fun t ht => ?_, fun l hl => ?_⟩
  · rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact (show (halfPath k θ b y g).run 0 = pt y from r2) ▸ ⟨y, hy, rfl⟩
    · exact r3 ⟨t, ⟨h, ht.2⟩, rfl⟩
  · have h2 := g1 l hl
    refine ⟨?_, ?_⟩
    · obtain ⟨n, hn⟩ := h2.geometry g2
      exact StrongMarkov.prefix_trans hn (g3 n)
    · obtain ⟨T, -, h3, h4, h5, h6⟩ := h2
      rw [h6]
      constructor
      · rw [N43_2Fin.crv_finish]
        rintro ⟨p, hp, h7⟩
        exact h4 (OnePoint.coe_injective h7 ▸ hp)
      · rw [Trk.trace_crv]
        refine image_mono (insert_subset (subset_closure hl) ?_)
        rintro _ ⟨t, ht, rfl⟩
        rcases (show t ≤ T from ht).lt_or_eq with h | rfl
        · exact subset_closure (h3 t h)
        · refine mem_closure_of_tendsto (b := 𝓝[<] t) (((h5.cont t ht).tendsto).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)) ?_
          filter_upwards [self_mem_nhdsWithin] with s hs using h3 s hs

theorem ae_rule (hk : 0 < k) (hk2 : k ≤ 2) (hb : b.valid) {y z : ℂ} (hy : y ∈ H) (hz : z ∈ H) :
    ∀ᵐ g ∂b.law, Rule (halfPath k θ b y g) (halfPath k θ b z g) := by
  by_cases h : y = z
  · subst h; exact (ae_rayed (θ := θ) hk hk2 hb hy).mono fun g hg => Rule.self hg.simple
  · exact N43_4Fin.sameStep k θ b y z hk hk2 hb hy hz h

theorem pre_im {P : Set Sph} (hP : IsCompact P) (hP' : IsConnected P) (h : P ⊆ half) : IsCompact (pt ⁻¹' P) ∧ IsConnected (pt ⁻¹' P) := by
  have h1 : P ⊆ range pt := h.trans (image_subset_range _ _)
  exact ⟨OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hP h1, hP'.preimage_of_isOpenMap OnePoint.coe_injective
    OnePoint.isOpenEmbedding_coe.isOpenMap h1⟩

/-- **A ray which passes close to `o` joins the ray from `o`** before it leaves a given neighbourhood. -/
theorem tail_half (hk : 0 < k) (hk2 : k ≤ 2) (hb : b.valid) (θ : ℝ) {z : ℕ → ℂ} (hz : ∀ i, z i ∈ H) (ho : o ∈ H) :
    ∀ᵐ g ∂b.law, ∀ V ∈ 𝓝 o, ∃ N ∈ 𝓝 o, N ⊆ V ∧ ∀ i, ∀ r ∈ Ico (0 : ℝ) 1, (halfPath k θ b (z i) g).run r ∈ pt '' N →
      ∃ t ∈ Icc r 1, ∃ s ∈ 𝕀, Joins (halfPath k θ b o g) s (halfPath k θ b (z i) g) t ∧
        (halfPath k θ b (z i) g).run '' Icc r t ⊆ pt '' V ∧ (halfPath k θ b o g).run '' Icc 0 s ⊆ pt '' V := by
  have hf : flowing k := ⟨hk, by linarith⟩
  have hw := ratW_basis (points hWin)
  obtain ⟨q, hq⟩ := N31_2Fin.exists_enum
  have hqr : ∀ A : Set ℂ, A ∩ dyadicSeeds ⊤ ⊆ range q := fun A x hx => hq ▸ hx.2
  have a3 : ∀ᵐ g ∂b.law, ∀ n, q n ∈ H → Rayed k θ b g (q n) := ae_all_iff.2 fun n => by
    by_cases h : q n ∈ H
    · exact (ae_rayed hk hk2 hb h).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h' => absurd h' h
  have s1 : ∀ᵐ g ∂b.law, ∀ n, q n ∈ H → Rule (halfPath k θ b o g) (halfPath k θ b (q n) g) := ae_all_iff.2 fun n => by
    by_cases h : q n ∈ H
    · exact (ae_rule hk hk2 hb ho h).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h' => absurd h' h
  have s2 : ∀ᵐ g ∂b.law, ∀ i n, q n ∈ H → Rule (halfPath k θ b (z i) g) (halfPath k θ b (q n) g) := ae_all_iff.2 fun i => ae_all_iff.2 fun n => by
    by_cases h : q n ∈ H
    · exact (ae_rule hk hk2 hb (hz i) h).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h' => absurd h' h
  have nr : ∀ᵐ g ∂b.law, ∀ l, o ∈ points (ratW (points hWin) l).1 → ∃ m : ℕ, ∀ n, q n ∈ points (ratW (points hWin) l).1 →
      dist (q n) o < 1 / ((m : ℝ) + 1) →
      ¬ Disjoint (codeO (sd k) o (θ * (sd k).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 g)).trace
        (codeO (sd k) (q n) (θ * (sd k).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 g)).trace :=
    ae_all_iff.2 fun l => by
      by_cases h : o ∈ points (ratW (points hWin) l).1
      · exact (near_half hf hb θ (hw.pair l) h).mono fun g hg _ => hg
      · exact ae_of_all _ fun g h' => absurd h' h
  have fk : ∀ᵐ g ∂b.law, ∀ i l l', ∀ (τ τ' : ℚ), ∀ O ∈ TopologicalSpace.countableBasis ℂ, (z i ∈ points (ratW (points hWin) l).1 ∧
      (ratW (points hWin) l').2 ≤ (ratW (points hWin) l).2 ∧ O ⊆ points (ratW (points hWin) l').1 ∧ (0 : ℝ) < τ ∧ (τ : ℝ) < τ' ∧ (τ' : ℝ) < 1) →
      (codeO (sd k) (z i) (θ * (sd k).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 g)).run τ ∈ pt '' O →
      ∃ n, q n ∈ points (ratW (points hWin) l').1 ∧ q n ∈ O ∧
      ¬ Disjoint ((codeO (sd k) (z i) (θ * (sd k).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2
          (restrictField (ratW (points hWin) l).2 g)).part τ τ').trace
        (codeO (sd k) (q n) (θ * (sd k).σ) (ratW (points hWin) l').1 (ratW (points hWin) l').2 (restrictField (ratW (points hWin) l').2 g)).trace :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun l => ae_all_iff.2 fun l' => ae_all_iff.2 fun τ => ae_all_iff.2 fun τ' =>
      (ae_ball_iff (TopologicalSpace.countable_countableBasis ℂ)).2 fun O hO => by
        by_cases h : z i ∈ points (ratW (points hWin) l).1 ∧ (ratW (points hWin) l').2 ≤ (ratW (points hWin) l).2 ∧
            O ⊆ points (ratW (points hWin) l').1 ∧ (0 : ℝ) < τ ∧ (τ : ℝ) < τ' ∧ (τ' : ℝ) < 1
        · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h
          exact (fork_half hf hb θ (hw.pair l) (hw.pair l') c2 c1 (hqr _) (TopologicalSpace.isOpen_of_mem_countableBasis hO) c3 c4 c5 c6).mono
            fun g hg _ => hg
        · exact ae_of_all _ fun g h' => absurd h' h
  filter_upwards [ae_rayed (θ := θ) hk hk2 hb ho, ae_all_iff.2 fun i => ae_rayed (θ := θ) hk hk2 hb (hz i), a3, s1, s2, nr, fk]
    with g A1 A2 A3 S1 S2 Nr Fk V hV
  obtain ⟨l, l1, l2⟩ := hw.ex {o} (interior V ∩ H) isCompact_singleton isConnected_singleton (isOpen_interior.inter hWin.isOpen)
    (singleton_subset_iff.2 ⟨mem_interior_iff_mem_nhds.2 hV, ho⟩) inter_subset_right
  have hol := singleton_subset_iff.1 l1
  have hpl := hw.pair l
  have l3 : closure (points (ratW (points hWin) l).1) ⊆ interior V ∩ H := (hpl.ins.2.trans subset_closure).trans l2
  obtain ⟨m, hm⟩ := Nr l hol
  have hN : ball o (1 / ((m : ℝ) + 1)) ∩ points (ratW (points hWin) l).1 ∈ 𝓝 o :=
    inter_mem (ball_mem_nhds _ (by positivity)) ((ratW (points hWin) l).1.isOpen.mem_nhds hol)
  have hNo : IsOpen (ball o (1 / ((m : ℝ) + 1)) ∩ points (ratW (points hWin) l).1) := isOpen_ball.inter (ratW (points hWin) l).1.isOpen
  refine ⟨_, hN, fun x hx => interior_subset (l3 (subset_closure hx.2)).1, fun i r hr hrN => ?_⟩
  set N := ball o (1 / ((m : ℝ) + 1)) ∩ points (ratW (points hWin) l).1 with hNdef
  set A := halfPath k θ b (z i) g
  set X := halfPath k θ b o g
  have hA := A2 i
  have hNp : IsOpen (pt '' N) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hNo
  -- a little later the ray is still in `N`
  obtain ⟨r₂, hr₂, hr₂1, hrr⟩ : ∃ r₂ > r, r₂ < 1 ∧ A.run '' Icc r r₂ ⊆ pt '' N := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 ((N43_4Fin.cont A).continuousAt.preimage_mem_nhds (hNp.mem_nhds hrN))
    refine ⟨min (r + ε / 2) ((r + 1) / 2), lt_min (by linarith) (by linarith [hr.2]), (min_le_right _ _).trans_lt (by linarith [hr.2]), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2.trans (min_le_left _ _)])
  -- a large window
  have hP : A.run '' Icc 0 r₂ ∪ pt '' closure (points (ratW (points hWin) l).2) ⊆ half := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hA.open_sub x ⟨hx.1, hx.2.trans_lt hr₂1⟩
    · exact ⟨x, (l2 hx).2, rfl⟩
  have hPn : A.run '' Icc 0 r₂ ∩ pt '' closure (points (ratW (points hWin) l).2) |>.Nonempty := by
    obtain ⟨p, hp, h1⟩ := hrN
    exact ⟨A.run r, ⟨r, ⟨hr.1, hr₂.le⟩, rfl⟩, p, subset_closure (hpl.ins.2 (subset_closure hp.2)), h1⟩
  obtain ⟨K1, K2⟩ := pre_im ((isCompact_Icc.image (N43_4Fin.cont A)).union (hpl.cpt.image OnePoint.continuous_coe))
    (((isConnected_Icc (hr.1.trans hr₂.le)).image _ (N43_4Fin.cont A).continuousOn).union hPn (hpl.c2.closure.image _ OnePoint.continuous_coe.continuousOn)) hP
  set P := A.run '' Icc 0 r₂ ∪ pt '' closure (points (ratW (points hWin) l).2) with hPdef
  obtain ⟨l', l1', l2'⟩ := hw.ex (pt ⁻¹' P) H K1 K2 hWin.isOpen (fun x hx => by
    obtain ⟨y, hy, e⟩ := hP hx; exact OnePoint.coe_injective e ▸ hy) subset_rfl
  have hpl' := hw.pair l'
  have hz0 : z i ∈ points (ratW (points hWin) l').1 := l1' (Or.inl ⟨0, ⟨le_rfl, hr.1.trans hr₂.le⟩, hA.start⟩)
  have hll : (ratW (points hWin) l).2 ≤ (ratW (points hWin) l').2 := fun x hx =>
    hpl'.ins.2 (subset_closure (l1' (Or.inr ⟨x, subset_closure hx, rfl⟩)))
  -- the code in the large window goes on after `r₂`
  obtain ⟨⟨t₀, ht₀, d1⟩, d2, -⟩ := hA.code l' hz0
  have ht₀r : r₂ < t₀ := by
    by_contra hcon
    refine d2 ?_
    rw [← d1, run_part_one]
    have h1 : A.run t₀ ∈ P := Or.inl ⟨t₀, ⟨ht₀.1, not_lt.1 hcon⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := hP h1
    exact ⟨y, l1' (show pt y ∈ P from e ▸ h1), e⟩
  have ht₀0 : 0 < t₀ := (hr.1.trans_lt hr₂).trans ht₀r
  obtain ⟨χ, hχ⟩ := N61_4Fin.part_clock A le_rfl ht₀0.le ht₀.2
  rw [d1] at hχ
  set C := codeO (sd k) (z i) (θ * (sd k).σ) (ratW (points hWin) l').1 (ratW (points hWin) l').2 (restrictField (ratW (points hWin) l').2 g)
  have hrun : ∀ x ∈ 𝕀, C.run (χ x) = A.run (t₀ * x) := fun x hx => by have := hχ.run x hx; simpa only [zero_add, sub_zero] using this
  have hst : StrictMonoOn χ 𝕀 := hχ.strict fun x hx y hy e => by
    simp only [zero_add, sub_zero] at e
    exact mul_left_cancel₀ ht₀0.ne' (hA.simple ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2, ht₀.2]⟩ ⟨by nlinarith [hy.1], by nlinarith [hy.1, hy.2, ht₀.2]⟩ e)
  have m1 : r / t₀ ∈ 𝕀 := ⟨div_nonneg hr.1 ht₀0.le, (div_le_one ht₀0).2 (hr₂.le.trans ht₀r.le)⟩
  have m2 : r₂ / t₀ ∈ 𝕀 := ⟨div_nonneg (hr.1.trans hr₂.le) ht₀0.le, (div_le_one ht₀0).2 ht₀r.le⟩
  obtain ⟨τ, hτ1, hτ2⟩ := exists_rat_btwn (hst m1 m2 (div_lt_div_of_pos_right hr₂ ht₀0))
  obtain ⟨τ', hτ3, hτ4⟩ := exists_rat_btwn hτ2
  have back : ∀ y ∈ Icc (τ : ℝ) τ', ∃ a ∈ Icc r r₂, C.run y = A.run a := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hχ.surj (y := y) ⟨(hχ.mem m1).1.trans (hτ1.le.trans hy.1), (hy.2.trans hτ4.le).trans (hχ.mem m2).2⟩
    refine ⟨t₀ * x, ⟨?_, ?_⟩, hrun x hx⟩
    · rw [← div_le_iff₀' ht₀0]; exact (hst.le_iff_le m1 hx).1 (hτ1.le.trans hy.1)
    · rw [← le_div_iff₀' ht₀0]; exact (hst.le_iff_le hx m2).1 (hy.2.trans hτ4.le)
  obtain ⟨a₀, ha₀, e₀⟩ := back τ ⟨le_rfl, hτ3.le⟩
  obtain ⟨p, hp, hpe⟩ := hrr ⟨a₀, ha₀, rfl⟩
  obtain ⟨O, hO, hpO, hON⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).mem_nhds_iff.1 (hNo.mem_nhds hp)
  obtain ⟨n, n1, n2, n3⟩ := Fk i l' l τ τ' O hO ⟨hz0, hll, fun x hx => (hON hx).2, (hχ.mem m1).1.trans_lt hτ1, hτ3, hτ4.trans_le (hχ.mem m2).2⟩
    ⟨p, hpO, hpe.trans e₀.symm⟩
  have hqH : q n ∈ H := (l3 (subset_closure n1)).2
  set B := halfPath k θ b (q n) g
  have hB := A3 n hqH
  obtain ⟨⟨t₁, ht₁, b1⟩, -, b3⟩ := hB.code l n1
  obtain ⟨⟨t₂, ht₂, x1⟩, -, x3⟩ := (A1.code l hol)
  -- `A` meets `B`
  obtain ⟨p₁, g1, g2⟩ := not_disjoint_iff.1 n3
  rw [N15_1.trace_part _ ((hχ.mem m1).1.trans hτ1.le) hτ3.le (hτ4.le.trans (hχ.mem m2).2)] at g1
  obtain ⟨y, hy, rfl⟩ := g1
  obtain ⟨a, ha, ea⟩ := back y hy
  rw [ea] at g2
  rw [← b1, trace_part _ le_rfl ht₁.1 ht₁.2] at g2
  obtain ⟨a₂, ha₂, e2⟩ := g2
  -- `X` meets `B`
  obtain ⟨p₂, g3, g4⟩ := not_disjoint_iff.1 (hm n n1 (hON n2).1)
  rw [← x1, trace_part _ le_rfl ht₂.1 ht₂.2] at g3
  rw [← b1, trace_part _ le_rfl ht₁.1 ht₁.2] at g4
  obtain ⟨s, hs, rfl⟩ := g3
  obtain ⟨t₃, ht₃, e3⟩ := g4
  rw [← b1, trace_part _ le_rfl ht₁.1 ht₁.2] at b3
  rw [← x1, trace_part _ le_rfl ht₂.1 ht₂.2] at x3
  have hh : pt '' closure (points (ratW (points hWin) l).1) ⊆ half := image_mono fun x hx => (l3 hx).2
  have hv : pt '' closure (points (ratW (points hWin) l).1) ⊆ pt '' V := image_mono fun x hx => interior_subset (l3 hx).1
  have ha1 : a ∈ 𝕀 := ⟨hr.1.trans ha.1, ha.2.trans hr₂1.le⟩
  obtain ⟨t, ht, s', hs', j1, j2, j3⟩ := join_three A1.simple hA.simple hB.simple (S1 n hqH) (S2 i n hqH) ha1 ⟨ha₂.1, ha₂.2.trans ht₁.2⟩
    ⟨hs.1, hs.2.trans ht₂.2⟩ ⟨ht₃.1, ht₃.2.trans ht₁.2⟩ e2.symm (e2 ▸ hh (b3 ⟨a₂, ha₂, rfl⟩)) e3.symm (hh (x3 ⟨s, hs, rfl⟩))
  have hBv : B.run '' Icc 0 (max a₂ t₃) ⊆ pt '' V := (image_mono (Icc_subset_Icc_right (max_le ha₂.2 ht₃.2))).trans (b3.trans hv)
  refine ⟨t, ⟨ha.1.trans ht.1, ht.2⟩, s', ⟨hs.1.trans hs'.1, hs'.2⟩, j1, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc ha.1 ht.1, image_union]
    refine union_subset (((image_mono (Icc_subset_Icc_right ha.2)).trans hrr).trans ((image_mono fun x hx => subset_closure hx.2).trans hv)) (j2.trans hBv)
  · rw [← Icc_union_Icc_eq_Icc hs.1 hs'.1, image_union]
    exact union_subset (((image_mono (Icc_subset_Icc_right hs.2)).trans x3).trans hv) (j3.trans hBv)

end IGBlueprint.Lib.N47_3Fin
