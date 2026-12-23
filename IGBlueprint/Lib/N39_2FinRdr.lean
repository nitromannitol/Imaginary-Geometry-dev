import IGBlueprint.Lib.N39_2FinCut
import IGBlueprint.Lib.N39_2FinJoint
import IGBlueprint.Lib.N39_2FinMeas

/-!
# Node 39.2: the reader

`rdr a T` tries the countably many pairs of windows `cw j.1 ⋐ cw j.2`. A pair is admitted if `cw j.2` around the seed is inside the
patch and the ray read there exits `cw j.1` after the time `T`. `measurable_rdr`: it is Borel. `rdr_eq`: its value, if the
readings are right for one pair of paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

theorem graph2 : PlaneGraph (sd 2) := (graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 fl2).1

/-- **The first success is measurable.** -/
theorem meas_first {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n))
    {f : ℕ → X → Z} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x => if h : ∃ n, x ∈ A n then some (f (Nat.find h) x) else none := by
  refine measurable_generateFrom ?_
  rintro _ (rfl | ⟨B, hB, rfl⟩)
  · have e : (fun x => if h : ∃ n, x ∈ A n then some (f (Nat.find h) x) else none) ⁻¹' {none} = (⋃ n, A n)ᶜ := by
      ext x
      by_cases h : ∃ n, x ∈ A n
      · simp only [mem_preimage, dite_eq_left h, mem_singleton_iff, mem_compl_iff, mem_iUnion]
        exact ⟨fun h1 => absurd h1 (Option.some_ne_none _), fun h1 => absurd h h1⟩
      · simp only [mem_preimage, dite_eq_right h, mem_singleton_iff, mem_compl_iff, mem_iUnion]
        exact ⟨fun _ => h, fun _ => trivial⟩
    rw [e]; exact (MeasurableSet.iUnion hA).compl
  · have e : (fun x => if h : ∃ n, x ∈ A n then some (f (Nat.find h) x) else none) ⁻¹' (some '' B) =
        ⋃ n, (A n ∩ ⋂ m ∈ Finset.range n, (A m)ᶜ) ∩ f n ⁻¹' B := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
      constructor
      · intro hx
        by_cases h : ∃ n, x ∈ A n
        · rw [dite_eq_left h] at hx
          obtain ⟨y, hy, he⟩ := hx
          exact ⟨Nat.find h, ⟨Nat.find_spec h, fun m hm => Nat.find_min h hm⟩, Option.some_injective _ he ▸ hy⟩
        · rw [dite_eq_right h] at hx
          obtain ⟨y, -, he⟩ := hx
          exact absurd he (Option.some_ne_none _)
      · rintro ⟨n, ⟨h1, h2⟩, h3⟩
        have h : ∃ n, x ∈ A n := ⟨n, h1⟩
        have hn : Nat.find h = n := (Nat.find_eq_iff h).2 ⟨h1, fun m hm => h2 m hm⟩
        rw [dite_eq_left h, hn]
        exact ⟨_, h3, rfl⟩
    rw [e]
    exact MeasurableSet.iUnion fun n =>
      ((hA n).inter (Finset.measurableSet_biInter _ fun m _ => (hA m).compl)).inter (hf n hB)

abbrev Pair := Finset (ℕ × ℕ) × Finset (ℕ × ℕ)

theorem exists_enumP : ∃ e : ℕ → Pair, Function.Surjective e := exists_surjective_nat Pair

/-- An enumeration of the pairs of windows. -/
def enP : ℕ → Pair := exists_enumP.choose

theorem enP_surj : Function.Surjective enP := exists_enumP.choose_spec

/-- The reading for one pair. -/
def cdv (c T : ℝ) (j : Pair) (x : ℂ × Patch) : Bool × Curve :=
  kap (cw j.1) T (lg fl2 graph2 (cw j.1) (cw j.2) (reduceField (sd 2).r (mv (cw j.2) c x)))

theorem measurable_cdv (c T : ℝ) (j : Pair) : Measurable (cdv c T j) :=
  (measurable_kap _ _).comp ((measurable_lg fl2 graph2 _ _).comp ((N22_1Fin.measurable_reduceField _).comp
    (measurable_mv (compact_cw j.2) c)))

/-- The admitted pairs. -/
def okj (c T : ℝ) (j : Pair) : Set (ℂ × Patch) :=
  {x | Pr (cw j.1) (cw j.2) ∧ x ∈ Dom (cw j.2) ∧ (cdv c T j x).1 = true}

theorem measurableSet_okj (c T : ℝ) (j : Pair) : MeasurableSet (okj c T j) :=
  (MeasurableSet.const _).inter ((measurableSet_Dom (compact_cw j.2)).inter
    ((measurable_fst.comp (measurable_cdv c T j)) (measurableSet_singleton true)))

/-- The pair for path `i` in the trial `n`. -/
def ix (n : ℕ) (i : Fin 2) : Pair := enP (if i = 0 then n.unpair.1 else n.unpair.2)

def okn (a : Fin 2 → ℝ) (T : ℝ) (n : ℕ) : Set (ℂ × Patch) := {x | ∀ i, x ∈ okj (a i * (sd 2).σ) T (ix n i)}

def forkn (a : Fin 2 → ℝ) (T : ℝ) (n : ℕ) (x : ℂ × Patch) : Fork :=
  fun i => (cdv (a i * (sd 2).σ) T (ix n i) x).2.map (translate x.1)

/-- **The reader.** -/
def rdr (a : Fin 2 → ℝ) (T : ℝ) (x : ℂ × Patch) : Option Fork :=
  if h : ∃ n, x ∈ okn a T n then some (forkn a T (Nat.find h) x) else none

theorem meas_trc {X : Type} [MeasurableSpace X] {f : X → ℂ} {g : X → Curve} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => (g x).map (translate (f x)) := by
  have h2 : Measurable fun x => (f x, g x) := hf.prodMk hg
  exact measurable_map_tr.comp h2

theorem measurable_rdr (a : Fin 2 → ℝ) (T : ℝ) : Measurable (rdr a T) := by
  refine meas_first (fun n => ?_) fun n => ?_
  · have e : okn a T n = ⋂ i, okj (a i * (sd 2).σ) T (ix n i) := by ext x; simp [okn]
    rw [e]; exact MeasurableSet.iInter fun i => measurableSet_okj _ _ _
  · refine measurable_pi_iff.2 fun i => ?_
    have h1 : Measurable fun x : ℂ × Patch => (cdv (a i * (sd 2).σ) T (ix n i) x).2 :=
      measurable_snd.comp (measurable_cdv (a i * (sd 2).σ) T (ix n i))
    exact meas_trc measurable_fst h1

theorem rdr_off (a : Fin 2 → ℝ) (T : ℝ) (z : ℂ) (B : Patch) (h : z ∉ points B.dom) : rdr a T (z, B) = none := by
  refine dite_eq_right ?_
  rintro ⟨n, hn⟩
  obtain ⟨h1, h2, -⟩ := hn 0
  have h3 := h2 0 (subset_closure (h1.2.2.2.1.2 (subset_closure h1.1)))
  rw [zero_add] at h3
  exact h h3

/-- The reading of a path is right: it is alive (`A`), its trace up to `T` is `c`, and `K` is the set of its points. -/
structure Right (c₀ T : ℝ) (x : ℂ × Patch) (A : Prop) (K : Set ℂ) (c : Curve) : Prop where
  read : ∀ j : Pair, Pr (cw j.1) (cw j.2) → x ∈ Dom (cw j.2) →
    cdv c₀ T j x = if A ∧ K ⊆ points (cw j.1) then (true, c) else (false, default)
  cpt : A → IsCompact K
  con : A → IsConnected K
  zero : (0 : ℂ) ∈ K

variable {c₀ T : ℝ} {x : ℂ × Patch} {A : Prop} {K : Set ℂ} {c : Curve}

theorem Right.val (h : Right c₀ T x A K c) {j : Pair} (hj : x ∈ okj c₀ T j) :
    (A ∧ (· + x.1) '' K ⊆ points x.2.dom) ∧ (cdv c₀ T j x).2 = c := by
  obtain ⟨h1, h2, h3⟩ := hj
  have h4 := h.read j h1 h2
  by_cases hA : A ∧ K ⊆ points (cw j.1)
  · rw [ite_eq_left hA] at h4
    refine ⟨⟨hA.1, ?_⟩, by rw [h4]⟩
    rintro _ ⟨w, hw, rfl⟩
    exact h2 w (subset_closure (h1.2.2.2.1.2 (subset_closure (hA.2 hw))))
  · rw [ite_eq_right hA] at h4
    rw [h4] at h3
    exact absurd h3 (by simp)

theorem Right.exists_ok (h : Right c₀ T x A K c) (hA : A) (hK : (· + x.1) '' K ⊆ points x.2.dom) :
    ∃ j, x ∈ okj c₀ T j := by
  have ho : IsOpen ((· + x.1) ⁻¹' points x.2.dom) := x.2.dom.isOpen.preimage (by fun_prop)
  obtain ⟨a, a1, a2, a3⟩ := exists_cw (h.cpt hA) (h.con hA) ho (image_subset_iff.1 hK)
  obtain ⟨b, b1, b2, b3⟩ := exists_cw (compact_cw a) a2.closure ho a3
  have hP : Pr (cw a) (cw b) := ⟨a1 h.zero, a2, b2, ⟨compact_cw a, b1⟩, compact_cw b⟩
  have hD : x ∈ Dom (cw b) := fun w hw => b3 hw
  refine ⟨(a, b), hP, hD, ?_⟩
  rw [h.read (a, b) hP hD, ite_eq_left ⟨hA, a1⟩]

/-- **The value of the reader.** -/
theorem rdr_eq {a : Fin 2 → ℝ} {A : Fin 2 → Prop} {K : Fin 2 → Set ℂ} {c : Fin 2 → Curve}
    (h : ∀ i, Right (a i * (sd 2).σ) T x (A i) (K i) (c i)) :
    rdr a T x = if (∀ i, A i) ∧ (⋃ i, (· + x.1) '' K i) ⊆ points x.2.dom then
      some (fun i => (c i).map (translate x.1)) else none := by
  by_cases hA : (∀ i, A i) ∧ (⋃ i, (· + x.1) '' K i) ⊆ points x.2.dom
  · rw [ite_eq_left hA]
    choose j hj using fun i => (h i).exists_ok (hA.1 i) ((subset_iUnion _ i).trans hA.2)
    obtain ⟨n₀, h0⟩ := enP_surj (j 0)
    obtain ⟨n₁, h1⟩ := enP_surj (j 1)
    have hn : ∃ n, x ∈ okn a T n := by
      refine ⟨Nat.pair n₀ n₁, fun i => ?_⟩
      have e : ix (Nat.pair n₀ n₁) i = j i := by
        fin_cases i
        · simp [ix, h0]
        · simp [ix, h1]
      rw [e]; exact hj i
    unfold rdr
    rw [dite_eq_left hn]
    congr 1
    funext i
    show (cdv _ _ _ _).2.map _ = _
    rw [((h i).val (Nat.find_spec hn i)).2]
  · rw [ite_eq_right hA]
    refine dite_eq_right ?_
    rintro ⟨n, hn⟩
    exact hA ⟨fun i => ((h i).val (hn i)).1.1, iUnion_subset fun i => ((h i).val (hn i)).1.2⟩

end IGBlueprint.Lib.N39_2Fin
