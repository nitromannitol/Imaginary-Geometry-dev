import IGBlueprint.Lib.N43_2FinCtc
import IGBlueprint.Lib.N43_2FinShf
import IGBlueprint.Lib.N43_2FinCls
import IGBlueprint.Lib.N28_4FinIso

/-!
# Node 43.2: a ray which joins the end of a given ray

`tailStep`: the step `TailStep` from the frozen statement of node 31.2. A short helper of 27.3 joins the given ray in its tail; by
the rule of contacts for equal angles (`contactStep`) the two rays then have the same positions, and so the same end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N28_2Fin (Co LocArc)
open IGBlueprint.Lib.N43_1Fin (half_fits half_greenian)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem ae_short_half (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {d : ℕ → ℂ} (hd : denseList hWin d) :
    ∀ᵐ h ∂b.law, ∀ r u v, r < u → u < v → (Passage.ray hWin z (halfRay k θ b z h) k θ).freshInterval r v →
      ∀ O ∈ 𝓝 ((Passage.ray hWin z (halfRay k θ b z h) k θ).pos r), ∃ i,
        (Passage.ray hWin z (halfRay k θ b z h) k θ).confinedHelper (Passage.ray hWin (d i) (halfRay k θ b (d i) h) k θ) k
          r u v O := by
  have hP := isProb_law hk hb
  have hHt := half_greenian.2.1
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right hHt
  let ζ : ℕ → ℂ := fun i => Nat.casesOn i z d
  have hζ : ∀ i, ζ i ∈ H := fun i => by cases i; exacts [hz, hd.1 ⟨_, rfl⟩]
  have hV : ∀ i, HalfVersion k θ b (ζ i) (halfRay k θ b (ζ i)) := fun i => version hk hb (hζ i)
  have hγ : Measurable fun (h : HField) i => halfRay k θ b (ζ i) h := measurable_pi_iff.2 fun i => (hV i).1
  have hfam : OrdinaryFamily (.proper hWin b.mean) k b.law ζ (fun _ => θ) id (fun h i => halfRay k θ b (ζ i) h) :=
    ⟨hk, half_fits hb, hP, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩, fun i => (hV i).2,
      indep_graph measurable_id hγ⟩
  have h1 := (frozen27_3 k hk).1 _ _ ζ θ id _ hfam (show denseList hWin (fun i => ζ (i + 1)) from hd)
  filter_upwards [h1] with h h2 r u v hru huv hfr O hO
  obtain ⟨i, hi, h3⟩ := h2 r u v hru huv hfr O hO
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  exact ⟨i, h3⟩

/-- Two rays with a common arc have the same later positions. -/
theorem ae_later (hk : flowing k) (hb : b.valid) {w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    ∀ᵐ h ∂b.law, ∀ s ∈ Lv k θ b w h, ∀ t ∈ Lv k θ b z h, Xr k θ b w h s = Xr k θ b z h t →
      Co (Xr k θ b w h) (Xr k θ b z h) s t → ∀ s' ∈ Lv k θ b w h, s ≤ s' →
        ∃ t' ∈ Lv k θ b z h, t ≤ t' ∧ Xr k θ b z h t' = Xr k θ b w h s' := by
  have h1 := contactStep k θ 0 b z w hk hb hz hw
  rw [Int.cast_zero, zero_mul, add_zero] at h1
  filter_upwards [h1] with h h2 s hs t ht hst hc
  exact (h2 s hs t ht hst).resolve_left fun h3 => h3.1 hc

/-- Two paths with the same later positions have the same end. -/
theorem same_end {w : ℂ} {x y : ℝ → ℂ} {I J : Set ℝ} (hP : Path z x I) (hQ : Path w y J) {s t : ℝ} (hs : s ∈ I)
    (h : ∀ s' ∈ I, s ≤ s' → ∃ t' ∈ J, t ≤ t' ∧ y t' = x s') (ht : t ∈ J) {q q' : Sph} (hq : q ∈ frontier half)
    (h1 : Tendsto (fun t => pt (x t)) (late I) (𝓝 q)) (h2 : Tendsto (fun t => pt (y t)) (late J) (𝓝 q')) : q = q' := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hqU, hqV, hd⟩ := t2_separation hne
  obtain ⟨b₁, hb₁, h3⟩ := (mem_late hQ.ne).1 (h2 (hV.mem_nhds hqV))
  set m := max b₁ t
  have hm : m ∈ J := by rcases max_choice b₁ t with h4 | h4 <;> simp only [m, h4] <;> assumption
  have hK : IsCompact (y '' Icc t m) := isCompact_Icc.image_of_continuousOn (hQ.cont.mono (hQ.oc.out ht hm))
  have hqK : q ∉ pt '' (y '' Icc t m) := by
    rintro ⟨v, ⟨r, hr, rfl⟩, rfl⟩
    rw [N17_2Far.isOpen_half.frontier_eq] at hq
    exact hq.2 ⟨y r, hQ.maps (hQ.oc.out ht hm hr), rfl⟩
  have hKc : IsClosed (pt '' (y '' Icc t m)) := (hK.image OnePoint.continuous_coe).isClosed
  have := neBot_late hP.ne hP.op
  obtain ⟨s', ⟨h4, h5⟩, h6, h7⟩ := ((h1.eventually ((hU.inter hKc.isOpen_compl).mem_nhds ⟨hqU, hqK⟩)).and (N25_6Fin.late_mem hs)).exists
  obtain ⟨t', h8, h9, h10⟩ := h s' h6 (le_of_lt h7)
  by_cases h11 : b₁ < t'
  · exact disjoint_left.1 hd h4 (h10 ▸ h3 ⟨h8, h11⟩)
  · exact h5 ⟨x s', ⟨t', ⟨h9, (not_lt.1 h11).trans (le_max_left _ _)⟩, h10⟩, rfl⟩

/-- **A ray from the dense list ends like the given ray and stays near its end.** -/
theorem tailStep (hE : Frozen31_2) : TailStep := by
  intro k θ b z d hk hb hz hd
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  filter_upwards [ae_short_half (θ := θ) hk hb hz hd, ae_fine_half (θ := θ) hk hb hz,
    ae_all_iff.2 fun i => ae_fine_half (θ := θ) hk hb (hdH i), ae_all_iff.2 fun i => ae_later (θ := θ) hk hb hz (hdH i),
    ae_all_iff.2 fun i => ae_later (θ := θ) hk hb (hdH i) hz, landStep hE k θ b z hk hb hz,
    ae_all_iff.2 fun i => landStep hE k θ b (d i) hk hb (hdH i)] with h h1 h2 h3 h4 h5 h6 h7 O hO a ha haO q hq
  have hP := path_of_fine h2
  -- a fresh interval in the tail
  obtain ⟨s₁, hs₁, has⟩ : ∃ s₁ ∈ Lv k θ b z h, a < s₁ := by
    have : (late (Lv k θ b z h)).NeBot := neBot_late hP.ne hP.op
    obtain ⟨s₁, h8⟩ := (Eventually.exists (f := late (Lv k θ b z h)) (N25_6Fin.late_mem ha))
    exact ⟨s₁, h8.1, h8.2⟩
  obtain ⟨r, v, h8, h9, h10, hfr⟩ := h2.exists_fresh (p := .flow k 0 0) (θ := θ) (j := 0) hs₁ has
  have hvI : v ∈ Lv k θ b z h := N28_2Fin.low_alive hs₁ h10.le
  have hrI : r ∈ Lv k θ b z h := N28_2Fin.low_alive hvI h9.le
  have e1 : ∀ t ∈ Lv k θ b z h, (Passage.ray hWin z (halfRay k θ b z h) k θ).pos t = Xr k θ b z h t := fun t ht => h2.pos_eq ht
  obtain ⟨i, s, hs, t, ht, w, hw, htw, hO', hag, -, -⟩ := h1 r ((r + v) / 2) v (by linarith) (by linarith) hfr O (by
    rw [e1 r hrI]; exact hO.mem_nhds (haO r hrI h8))
  have hsv : s < v := by linarith [hs.2]
  have hsI : s ∈ Lv k θ b z h := N28_2Fin.low_alive hvI hsv.le
  have e2 : ∀ t ∈ Lv k θ b (d i) h, (Passage.ray hWin (d i) (halfRay k θ b (d i) h) k θ).pos t = Xr k θ b (d i) h t :=
    fun t ht => (h3 i).pos_eq ht
  change t ∈ Lv k θ b (d i) h at ht
  change w ∈ Lv k θ b (d i) h at hw
  have hQ := path_of_fine (h3 i)
  -- the common arc
  have hco : Co (Xr k θ b z h) (Xr k θ b (d i) h) s t := by
    have hp := hag.1
    rw [N28_2Fin.piece_arc, N28_2Fin.piece_arc] at hp
    obtain ⟨ς, e3, e5, e4⟩ := fol_of_piece hsv htw
      (fun p hp => N28_2Fin.locArc_of ((h2.isPath (p := .flow k 0 0) (θ := θ) (j := 0)).arc p (N28_2Fin.low_alive hvI hp.2)))
      (fun p hp => N28_2Fin.locArc_of (((h3 i).isPath (p := .flow k 0 0) (θ := θ) (j := 0)).arc p (N28_2Fin.low_alive hw hp.2))) hp
    refine ⟨v, hsv, ς, e3, e4.cont, e4.mono, fun p hp => ?_⟩
    have h11 := e4.maps hp
    rw [e5] at h11
    exact (e2 _ (N28_2Fin.low_alive hw h11.2)).symm.trans ((e4.pos p hp).trans (e1 p (N28_2Fin.low_alive hvI hp.2)))
  have hst : Xr k θ b z h s = Xr k θ b (d i) h t := by
    obtain ⟨u, hu, σ, e3, e4⟩ := hco
    rw [← e4.pos s ⟨le_rfl, le_of_lt hu⟩, e3]
  -- the later positions
  have E1 := h4 i t ht s hsI hst.symm hco.symm
  have E2 := h5 i s hsI t ht hst hco
  have hOt : ∀ t' ≤ t, Xr k θ b (d i) h t' ∈ O := fun t' h11 => hO' (subset_closure
    ⟨t', ⟨N28_2Fin.low_alive ht h11, h11⟩, e2 t' (N28_2Fin.low_alive ht h11)⟩)
  refine ⟨i, ?_, fun t' ht' => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := ht
    obtain ⟨h11, -⟩ := trk_fine (h3 i) n
    refine hO' (mem_closure_of_tendsto h11.bot ?_)
    filter_upwards [Iic_mem_atBot t] with t' h12
    have h13 : t' ∈ Lv k θ b (d i) h := ⟨n, le_trans h12 hn⟩
    exact ⟨t', ⟨h13, h12⟩, e2 t' h13⟩
  · rcases le_total t' t with h11 | h11
    · exact hOt t' h11
    · obtain ⟨s', h12, h13, h14⟩ := E1 t' ht' h11
      rw [← h14]
      exact haO s' h12 (by linarith [hs.1])
  · obtain ⟨q₀, h11, h12⟩ := h6
    obtain ⟨q', h13, h14⟩ := h7 i
    have : (late (Lv k θ b z h)).NeBot := neBot_late hP.ne hP.op
    have h15 : q₀ = q := tendsto_nhds_unique (lands_iff.1 h12) (lands_iff.1 hq)
    have h16 := same_end hP hQ hsI E2 ht (h15 ▸ h11) (lands_iff.1 hq) (lands_iff.1 h14)
    rw [h16]; exact h14

/-- **The ray misses a null set**, from the frozen statement of node 31.2. -/
theorem nullStep (hE : Frozen31_2) : NullStep := nullStep_of (tailStep hE) (shiftStep hE)

end IGBlueprint.Lib.N43_2Fin
