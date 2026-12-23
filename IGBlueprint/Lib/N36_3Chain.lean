import IGBlueprint.Lib.N36_3Agree
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N36_3Prefix
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N61_1C

/-!
# Node 36.3: a chain of nested arcs has a limit curve

An increasing chain of prefixes need not extend to a curve. It does when the number of disjoint
pieces of size `ε` is bounded along the chain (`chain_curve`). That number is bounded for a
continuous function, and survives monotone changes of clock and changes of representative.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

/-- `N` pieces of `f` of size at least `ε`, one after the other, inside `S`. -/
def OscOn {α : Type*} [Preorder α] (f : α → Sph) (S : Set α) (ε : ℝ) (N : ℕ) : Prop :=
  ∃ x y : Fin N → α, (∀ i, x i ∈ S ∧ y i ∈ S ∧ x i ≤ y i ∧ ε ≤ sdist (f (x i)) (f (y i))) ∧
    ∀ i j, i < j → y i ≤ x j

/-- A bounded number of such pieces for every size. -/
def Tame {α : Type*} [Preorder α] (f : α → Sph) (S : Set α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ¬ OscOn f S ε N

theorem oscOn_mono {α β : Type*} [Preorder α] [Preorder β] {f : α → Sph} {g : β → Sph}
    {S : Set α} {T : Set β} {φ : α → β} (hm : MonotoneOn φ S) (hS : MapsTo φ S T)
    {ε ε' : ℝ} {N : ℕ}
    (hf : ∀ x ∈ S, ∀ y ∈ S, ε ≤ sdist (f x) (f y) → ε' ≤ sdist (g (φ x)) (g (φ y)))
    (h : OscOn f S ε N) : OscOn g T ε' N := by
  obtain ⟨x, y, hxy, hsep⟩ := h
  refine ⟨φ ∘ x, φ ∘ y, fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨hx, hy, hle, hd⟩ := hxy i
    exact ⟨hS hx, hS hy, hm hx hy hle, hf _ hx _ hy hd⟩
  · exact hm (hxy i).2.1 (hxy j).1 (hsep i j hij)

theorem tame_unit {f : unitInterval → Sph} (hf : Continuous f) : Tame f univ := by
  intro ε hε
  set A : Set (unitInterval × unitInterval) := {p | ε ≤ sdist (f p.1) (f p.2)} with hA
  have hAc : IsCompact A := (isClosed_le continuous_const
    (CurveRepMeasurable.continuous_sdist.comp ((hf.comp continuous_fst).prodMk
      (hf.comp continuous_snd)))).isCompact
  have hd : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ A, δ ≤ |(p.2 : ℝ) - p.1| := by
    rcases A.eq_empty_or_nonempty with e | hne
    · exact ⟨1, one_pos, fun p hp => by simp [e] at hp⟩
    have hc : Continuous fun p : unitInterval × unitInterval => |(p.2 : ℝ) - p.1| :=
      ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp continuous_fst)).abs
    obtain ⟨p, hp, hmin⟩ := hAc.exists_isMinOn hne hc.continuousOn
    refine ⟨_, abs_pos.2 (sub_ne_zero.2 fun e => ?_), fun q hq => hmin hq⟩
    have h1 : p.2 = p.1 := Subtype.ext e
    have h2 : ε ≤ sdist (f p.1) (f p.2) := hp
    rw [h1, CurveBorel.sdist_self] at h2
    exact absurd h2 (not_le.2 hε)
  obtain ⟨δ, hδ, hmin⟩ := hd
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun ⟨x, y, hxy, hsep⟩ => ?_⟩
  have key : ∀ n (hn : n < N), ((n : ℝ) + 1) * δ ≤ (y ⟨n, hn⟩ : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro hn
      obtain ⟨-, -, hle, hdist⟩ := hxy ⟨0, hn⟩
      have h1 := hmin (x ⟨0, hn⟩, y ⟨0, hn⟩) hdist
      rw [abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hle))] at h1
      have h2 := (x ⟨0, hn⟩).2.1
      push_cast
      linarith
    | succ n ih =>
      intro hn
      obtain ⟨-, -, hle, hdist⟩ := hxy ⟨n + 1, hn⟩
      have h1 := hmin (x ⟨n + 1, hn⟩, y ⟨n + 1, hn⟩) hdist
      rw [abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hle))] at h1
      have h2 : (y ⟨n, by omega⟩ : ℝ) ≤ x ⟨n + 1, hn⟩ :=
        Subtype.coe_le_coe.2 (hsep _ _ (Nat.lt_succ_self n))
      have h3 := ih (by omega)
      push_cast at h3 ⊢
      linarith
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · rw [h0, Nat.cast_zero] at hN
    exact absurd hN (not_lt.2 (by positivity))
  have h1 := key (N - 1) (by omega)
  have h2 := (y ⟨N - 1, by omega⟩).2.2
  rw [Nat.cast_sub h0, Nat.cast_one, sub_add_cancel] at h1
  rw [div_lt_iff₀ hδ] at hN
  linarith

/-- Tameness does not depend on the representative of a curve. -/
theorem tame_matchCost {p q : RawCurve} (h : matchCost p q = 0) {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (ho : OscOn q univ ε N) : OscOn p univ (ε / 2) N := by
  have h' : matchCost q p = 0 := by rwa [matchCost_comm]
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (show matchCost q p < ε / 4 by rw [h']; linarith)
  refine oscOn_mono (f := q) (g := p) (φ := e) (e.monotone.monotoneOn _) (mapsTo_univ _ _)
    (fun x _ y _ hxy => ?_) ho
  have h1 := (CurveBorel.le_mc q p e x).trans_lt he
  have h2 := (CurveBorel.le_mc q p e y).trans_lt he
  have h3 := CurveBorel.sdist_triangle (q x) (p (e x)) (q y)
  have h4 := CurveBorel.sdist_triangle (p (e x)) (p (e y)) (q y)
  rw [CurveBorel.sdist_comm (p (e y))] at h4
  linarith

theorem tame_of_matchCost {p q : RawCurve} (h : matchCost p q = 0) (hp : Tame p univ) :
    Tame q univ := by
  intro ε hε
  obtain ⟨N, hN⟩ := hp (ε / 2) (half_pos hε)
  exact ⟨N, fun ho => hN (tame_matchCost h hε ho)⟩

/-- A function with boundedly many large pieces has a limit at the right end. -/
theorem tame_limit (F : ℝ≥0 → Sph) (hF : ContinuousOn F (Iio 1)) (ht : Tame F (Iio 1)) :
    ∃ l, Tendsto F (𝓝[<] 1) (𝓝 l) := by
  haveI : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsWithin_Iio_neBot'
    ⟨(0 : ℝ≥0), show (0 : ℝ≥0) < 1 from zero_lt_one⟩ le_rfl
  obtain ⟨l, -, hl⟩ := isCompact_univ.exists_mapClusterPt (f := 𝓝[<] (1 : ℝ≥0)) (u := F)
    (by simp)
  refine ⟨l, ?_⟩
  by_contra hn
  have h2 : ∃ l', l' ≠ l ∧ MapClusterPt l' (𝓝[<] (1 : ℝ≥0)) F := by
    by_contra h
    push Not at h
    exact hn (isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp)
      fun y _ hy => by_contra fun c => h y c hy)
  obtain ⟨l', hne, hl'⟩ := h2
  have hd : 0 < sdist l l' := lt_of_le_of_ne (IGBlueprint.Lib.sdist_nonneg _ _) fun e => by
    letI := CurveBorel.sphMetric
    exact hne (dist_le_zero.1 ((CurveBorel.dist_le_sdist l l').trans_eq e.symm)).symm
  set d := sdist l l' with hdd
  have near : ∀ (m : Sph), MapClusterPt m (𝓝[<] (1 : ℝ≥0)) F → ∀ a < (1 : ℝ≥0),
      ∃ x, a < x ∧ x < 1 ∧ sdist m (F x) < d / 3 := by
    intro m hm a ha
    have h1 : {z | sdist m z < d / 3} ∈ 𝓝 m := by
      refine (isOpen_lt (CurveRepMeasurable.continuous_sdist.comp
        (continuous_const.prodMk continuous_id)) continuous_const).mem_nhds ?_
      show sdist m m < d / 3
      rw [CurveBorel.sdist_self]
      linarith
    have h2 := (mapClusterPt_iff_frequently.1 hm _ h1).and_eventually
      (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)) self_mem_nhdsWithin)
    obtain ⟨x, hx, hxa, hx1⟩ := h2.exists
    exact ⟨x, hxa, hx1, hx⟩
  have pair : ∀ a < (1 : ℝ≥0), ∃ x y, a < x ∧ x ≤ y ∧ y < 1 ∧ d / 3 ≤ sdist (F x) (F y) := by
    intro a ha
    obtain ⟨x, hxa, hx1, hx⟩ := near l hl a ha
    obtain ⟨y, hxy, hy1, hy⟩ := near l' hl' x hx1
    refine ⟨x, y, hxa, hxy.le, hy1, ?_⟩
    have h3 := CurveBorel.sdist_triangle l (F x) l'
    have h4 := CurveBorel.sdist_triangle (F x) (F y) l'
    rw [CurveBorel.sdist_comm (F y)] at h4
    linarith
  have many : ∀ N, ∀ a < (1 : ℝ≥0), ∃ x y : Fin N → ℝ≥0,
      (∀ i, a < x i ∧ x i ≤ y i ∧ y i < 1 ∧ d / 3 ≤ sdist (F (x i)) (F (y i))) ∧
      ∀ i j, i < j → y i ≤ x j := by
    intro N
    induction N with
    | zero => exact fun a _ => ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ N ih =>
      intro a ha
      obtain ⟨x0, y0, h1, h2, h3, h4⟩ := pair a ha
      obtain ⟨x, y, h5, h6⟩ := ih y0 h3
      refine ⟨Fin.cons x0 x, Fin.cons y0 y, fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.cases ?_ (fun k => ?_) i
        · simpa using ⟨h1, h2, h3, h4⟩
        · simp only [Fin.cons_succ]
          exact ⟨(h1.trans_le h2).trans (h5 k).1, (h5 k).2⟩
      · revert hij
        refine Fin.cases ?_ (fun k => ?_) j
        · exact fun c => absurd c (Fin.not_lt_zero i)
        · refine Fin.cases ?_ (fun m => ?_) i
          · intro _
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact (h5 k).1.le
          · intro c
            simp only [Fin.cons_succ]
            exact h6 m k (Fin.succ_lt_succ_iff.1 c)
  obtain ⟨N, hN⟩ := ht (d / 3) (by linarith)
  obtain ⟨x, y, h5, h6⟩ := many N 0 zero_lt_one
  exact hN ⟨x, y, fun i => ⟨(h5 i).2.1.trans_lt (h5 i).2.2.1, (h5 i).2.2.1,
    (h5 i).2.1, (h5 i).2.2.2⟩, h6⟩

/-- Ends of the pieces of the common clock. -/
def chE (n : ℕ) : ℝ≥0 := 1 - 2⁻¹ ^ (n + 1)

theorem chE_lt (n : ℕ) : chE n < 1 := tsub_lt_self zero_lt_one (by positivity)

theorem chE_pos (n : ℕ) : 0 < chE n :=
  tsub_pos_of_lt (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ one_lt_two) n.succ_ne_zero)

theorem chE_strict : StrictMono chE := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h1 : (2⁻¹ : ℝ≥0) ^ (n + 1 + 1) < 2⁻¹ ^ (n + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ one_lt_two)
      (Nat.lt_succ_self _)
  have h2 : (2⁻¹ : ℝ≥0) ^ (n + 1) ≤ 1 :=
    pow_le_one₀ bot_le (inv_le_one_of_one_le₀ one_le_two)
  exact tsub_lt_tsub_left_of_le h2 h1

theorem chE_cofinal {z : ℝ≥0} (hz : z < 1) : ∃ n, z ≤ chE n := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (tsub_pos_of_lt hz)
    (inv_lt_one_of_one_lt₀ (one_lt_two : (1 : ℝ≥0) < 2))
  refine ⟨n, le_tsub_of_add_le_left ?_⟩
  have h1 : (2⁻¹ : ℝ≥0) ^ (n + 1) ≤ 2⁻¹ ^ n :=
    pow_le_pow_of_le_one bot_le (inv_le_one_of_one_le₀ one_le_two) (Nat.le_succ _)
  rw [add_comm]
  exact (lt_tsub_iff_left.1 (h1.trans_lt hn)).le

section
variable (s t : ℕ → ℝ≥0) (σ : ℕ → ℝ≥0 → ℝ≥0)

/-- The clock of the `n`-th arc of a chain, read on a common clock. -/
def chK : ℕ → ℝ≥0 → ℝ≥0
  | 0, z => s 0 + (t 0 - s 0) * (z / chE 0)
  | n + 1, z => if z ≤ chE n then σ n (chK n z)
      else σ n (t n) + (t (n + 1) - σ n (t n)) * ((z - chE n) / (chE (n + 1) - chE n))

variable (hst : ∀ n, s n ≤ t n) (hσc : ∀ n, ContinuousOn (σ n) (Icc (s n) (t n)))
  (hσm : ∀ n, MonotoneOn (σ n) (Icc (s n) (t n))) (h0 : ∀ n, σ n (s n) = s (n + 1))
  (h1 : ∀ n, σ n (t n) ≤ t (n + 1))
include hst hσc hσm h0 h1

theorem chK_spec (n : ℕ) : chK s t σ n 0 = s n ∧ chK s t σ n (chE n) = t n ∧
    ContinuousOn (chK s t σ n) (Icc 0 (chE n)) ∧ MonotoneOn (chK s t σ n) (Icc 0 (chE n)) ∧
    MapsTo (chK s t σ n) (Icc 0 (chE n)) (Icc (s n) (t n)) := by
  induction n with
  | zero =>
    have hle : ∀ z ∈ Icc (0 : ℝ≥0) (chE 0), z / chE 0 ≤ 1 := fun z hz =>
      div_le_one_of_le₀ hz.2 bot_le
    have hmono : Monotone (chK s t σ 0) := fun a b hab => by
      unfold chK
      gcongr
    have e0 : chK s t σ 0 0 = s 0 := by simp [chK]
    have e1 : chK s t σ 0 (chE 0) = t 0 := by
      simp [chK, div_self (chE_pos 0).ne', add_tsub_cancel_of_le (hst 0)]
    refine ⟨e0, e1, ?_, hmono.monotoneOn _, fun z hz => ?_⟩
    · have e : chK s t σ 0 = fun z => s 0 + (t 0 - s 0) * (z / chE 0) := by
        funext z
        simp only [chK]
      rw [e]
      exact (continuous_const.add
        (continuous_const.mul (continuous_id.div_const _))).continuousOn
    · exact ⟨e0 ▸ hmono bot_le, e1 ▸ hmono hz.2⟩
  | succ n ih =>
    obtain ⟨i0, i1, ic, im, imap⟩ := ih
    have hE := chE_strict (Nat.lt_succ_self n)
    have hsub : (0 : ℝ≥0) < chE (n + 1) - chE n := tsub_pos_of_lt hE
    set g : ℝ≥0 → ℝ≥0 := fun z =>
      σ n (t n) + (t (n + 1) - σ n (t n)) * ((z - chE n) / (chE (n + 1) - chE n)) with hg
    have hgc : Continuous g := continuous_const.add (continuous_const.mul
      ((continuous_id.sub continuous_const).div_const _))
    have hgm : Monotone g := fun a b hab => by
      simp only [hg]
      gcongr
    have hge : g (chE n) = σ n (t n) := by simp [hg]
    have hg1 : g (chE (n + 1)) = t (n + 1) := by
      simp only [hg]
      rw [div_self hsub.ne', mul_one, add_tsub_cancel_of_le (h1 n)]
    have hlow : ∀ z ∈ Icc (0 : ℝ≥0) (chE n),
        chK s t σ (n + 1) z = σ n (chK s t σ n z) := fun z hz => by
      show (if z ≤ chE n then _ else _) = _
      rw [if_pos hz.2]
    have hhigh : ∀ z ∈ Icc (chE n) (chE (n + 1)), chK s t σ (n + 1) z = g z := by
      intro z hz
      show (if z ≤ chE n then _ else _) = _
      split_ifs with c
      · have e : z = chE n := le_antisymm c hz.1
        rw [e, i1, hge]
      · rfl
    have hun : Icc (0 : ℝ≥0) (chE (n + 1)) = Icc 0 (chE n) ∪ Icc (chE n) (chE (n + 1)) :=
      (Icc_union_Icc_eq_Icc bot_le hE.le).symm
    have e0 : chK s t σ (n + 1) 0 = s (n + 1) := by
      rw [hlow 0 ⟨le_rfl, bot_le⟩, i0, h0]
    have e1 : chK s t σ (n + 1) (chE (n + 1)) = t (n + 1) := by
      rw [hhigh _ ⟨hE.le, le_rfl⟩, hg1]
    have hm1 : MonotoneOn (chK s t σ (n + 1)) (Icc 0 (chE n)) := fun a ha b hb hab => by
      rw [hlow a ha, hlow b hb]
      exact hσm n (imap ha) (imap hb) (im ha hb hab)
    have hm2 : MonotoneOn (chK s t σ (n + 1)) (Icc (chE n) (chE (n + 1))) :=
      fun a ha b hb hab => by
        rw [hhigh a ha, hhigh b hb]
        exact hgm hab
    have hmono : MonotoneOn (chK s t σ (n + 1)) (Icc 0 (chE (n + 1))) := by
      rw [hun]
      exact hm1.union_right hm2 (isGreatest_Icc bot_le) (isLeast_Icc hE.le)
    refine ⟨e0, e1, ?_, hmono, fun z hz => ?_⟩
    · rw [hun]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact ((hσc n).comp ic imap).congr hlow
      · exact hgc.continuousOn.congr hhigh
    · exact ⟨e0 ▸ hmono ⟨le_rfl, bot_le⟩ hz hz.1, e1 ▸ hmono hz ⟨bot_le, le_rfl⟩ hz.2⟩

end

/-- A chain of nested arcs with uniformly boundedly many large pieces lies on one curve. -/
theorem chain_curve (G : ℕ → ℝ≥0 → Sph) (hG : ∀ n, Continuous (G n)) (s t : ℕ → ℝ≥0)
    (σ : ℕ → ℝ≥0 → ℝ≥0) (hst : ∀ n, s n ≤ t n)
    (hσc : ∀ n, ContinuousOn (σ n) (Icc (s n) (t n)))
    (hσm : ∀ n, MonotoneOn (σ n) (Icc (s n) (t n))) (h0 : ∀ n, σ n (s n) = s (n + 1))
    (h1 : ∀ n, σ n (t n) ≤ t (n + 1))
    (he : ∀ n, ∀ x ∈ Icc (s n) (t n), G (n + 1) (σ n x) = G n x)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, ¬ OscOn (G n) (Icc (s n) (t n)) ε N) :
    ∃ c : Curve, ∀ n, (Curve.ofFun fun x => G n (s n + (t n - s n) * x.toNNReal)).Prefix c := by
  have K := chK_spec s t σ hst hσc hσm h0 h1
  set N : ℝ≥0 → ℕ := fun z => if hz : z < 1 then Nat.find (chE_cofinal hz) else 0 with hN
  set C : ℝ≥0 → Sph := fun z => G (N z) (chK s t σ (N z) z) with hC
  have coh : ∀ n m, n ≤ m → ∀ z ∈ Icc (0 : ℝ≥0) (chE n),
      G m (chK s t σ m z) = G n (chK s t σ n z) := by
    intro n m hnm z hz
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      have hzm : z ∈ Icc (0 : ℝ≥0) (chE m) := ⟨hz.1, hz.2.trans (chE_strict.monotone hnm)⟩
      have e : chK s t σ (m + 1) z = σ m (chK s t σ m z) := by
        show (if z ≤ chE m then _ else _) = _
        rw [if_pos hzm.2]
      rw [e, he m _ ((K m).2.2.2.2 hzm), ih]
  have hCeq : ∀ n, ∀ z ∈ Icc (0 : ℝ≥0) (chE n), C z = G n (chK s t σ n z) := by
    intro n z hz
    have hz1 : z < 1 := hz.2.trans_lt (chE_lt n)
    have e : N z = Nat.find (chE_cofinal hz1) := dif_pos hz1
    have hle : N z ≤ n := e ▸ Nat.find_min' _ hz.2
    have hzN : z ≤ chE (N z) := e ▸ Nat.find_spec (chE_cofinal hz1)
    exact (coh (N z) n hle z ⟨bot_le, hzN⟩).symm
  have hCc : ContinuousOn C (Iio 1) := by
    intro z hz
    obtain ⟨n, hn⟩ := chE_cofinal hz
    have hlt : z < chE (n + 1) := hn.trans_lt (chE_strict (Nat.lt_succ_self n))
    have hmem : Icc (0 : ℝ≥0) (chE (n + 1)) ∈ 𝓝 z :=
      mem_of_superset (Iio_mem_nhds hlt) fun x hx => ⟨bot_le, le_of_lt hx⟩
    have h2 : ContinuousOn C (Icc 0 (chE (n + 1))) :=
      ((hG _).comp_continuousOn (K (n + 1)).2.2.1).congr (hCeq (n + 1))
    exact (h2.continuousAt hmem).continuousWithinAt
  have hCt : Tame C (Iio 1) := by
    intro ε hε
    obtain ⟨M, hM⟩ := ht ε hε
    refine ⟨M, fun ⟨x, y, hxy, hsep⟩ => ?_⟩
    have : ∃ n, ∀ i, y i ≤ chE n := by
      choose m hm using fun i => chE_cofinal (hxy i).2.1
      exact ⟨Finset.univ.sup m, fun i =>
        (hm i).trans (chE_strict.monotone (Finset.le_sup (Finset.mem_univ i)))⟩
    obtain ⟨n, hn⟩ := this
    have hx : ∀ i, x i ∈ Icc (0 : ℝ≥0) (chE n) := fun i => ⟨bot_le, (hxy i).2.2.1.trans (hn i)⟩
    have hy : ∀ i, y i ∈ Icc (0 : ℝ≥0) (chE n) := fun i => ⟨bot_le, hn i⟩
    refine hM n ⟨fun i => chK s t σ n (x i), fun i => chK s t σ n (y i), fun i => ?_,
      fun i j hij => (K n).2.2.2.1 (hy i) (hx j) (hsep i j hij)⟩
    refine ⟨(K n).2.2.2.2 (hx i), (K n).2.2.2.2 (hy i),
      (K n).2.2.2.1 (hx i) (hy i) (hxy i).2.2.1, ?_⟩
    rw [← hCeq n _ (hx i), ← hCeq n _ (hy i)]
    exact (hxy i).2.2.2
  obtain ⟨l, hl⟩ := tame_limit C hCc hCt
  set D : ℝ≥0 → Sph := fun z => if z < 1 then C z else l with hD
  have hDc : ContinuousOn D (Iic 1) := by
    intro z hz
    rcases lt_or_eq_of_le (show z ≤ 1 from hz) with c | c
    · have h2 : D =ᶠ[𝓝 z] C := by
        filter_upwards [Iio_mem_nhds c] with x hx using if_pos hx
      exact ((hCc.continuousAt (Iio_mem_nhds c)).congr h2.symm).continuousWithinAt
    · subst c
      have h3 : D 1 = l := if_neg (lt_irrefl _)
      rw [← Iio_insert, continuousWithinAt_insert_self]
      show Tendsto D (𝓝[<] 1) (𝓝 (D 1))
      rw [h3]
      refine hl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (if_pos hx).symm
  set F : ℝ → Sph := fun u => D u.toNNReal with hF
  have hFc : ContinuousOn F unitInterval :=
    hDc.comp continuous_real_toNNReal.continuousOn
      fun u hu => Real.toNNReal_le_one.2 hu.2
  refine ⟨Curve.ofFun F, fun n => ?_⟩
  have hE : ((chE n : ℝ≥0) : ℝ) ∈ unitInterval :=
    ⟨(chE n).2, by exact_mod_cast (chE_lt n).le⟩
  have hp := prefix_ofFun hFc hE
  have e1 : (Curve.ofFun fun u => F ((chE n : ℝ) * u)) =
      Curve.ofFun fun u => C (0 + (chE n - 0) * u.toNNReal) := by
    refine N1_2.ofFun_congr fun u hu => ?_
    have h2 : ((chE n : ℝ) * u).toNNReal = 0 + (chE n - 0) * u.toNNReal := by
      rw [Real.toNNReal_mul (chE n).coe_nonneg, Real.toNNReal_coe, zero_add, tsub_zero]
    show D _ = _
    rw [h2]
    have h3 : 0 + (chE n - 0) * u.toNNReal < 1 := by
      rw [zero_add, tsub_zero]
      exact (mul_le_of_le_one_right bot_le (Real.toNNReal_le_one.2 hu.2)).trans_lt (chE_lt n)
    exact if_pos h3
  have e2 := ofFun_timeChange (f := fun x => C (min x (chE n))) (g := G n) (hG n)
    (σ := fun x => chK s t σ n (min x (chE n))) (t := chE n)
    (((K n).2.2.1.comp (continuous_id.min continuous_const).continuousOn
      fun x _ => ⟨bot_le, min_le_right _ _⟩))
    (fun a _ b _ hab => (K n).2.2.2.1 ⟨bot_le, min_le_right _ _⟩ ⟨bot_le, min_le_right _ _⟩
      (min_le_min_right _ hab))
    (fun x _ => hCeq n _ ⟨bot_le, min_le_right _ _⟩) (a := 0) (b := chE n) bot_le le_rfl
  have e3 : (Curve.ofFun fun u => C (min (0 + (chE n - 0) * u.toNNReal) (chE n))) =
      Curve.ofFun fun u => C (0 + (chE n - 0) * u.toNNReal) := by
    refine N1_2.ofFun_congr fun u hu => ?_
    rw [min_eq_left]
    rw [zero_add, tsub_zero]
    exact mul_le_of_le_one_right bot_le (Real.toNNReal_le_one.2 hu.2)
  have e4 : chK s t σ n (min 0 (chE n)) = s n := by
    rw [min_eq_left (show (0 : ℝ≥0) ≤ chE n from bot_le)]
    exact (K n).1
  have e5 : chK s t σ n (min (chE n) (chE n)) = t n := by
    rw [min_self]
    exact (K n).2.1
  simp only [e4, e5] at e2
  rw [e2, e3, ← e1]
  exact hp

end IGBlueprint.Lib.N36_3
