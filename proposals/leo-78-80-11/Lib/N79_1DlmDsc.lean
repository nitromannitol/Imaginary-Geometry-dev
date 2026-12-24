import IGBlueprint.Lib.N79_1DlmPln
import IGBlueprint.Lib.N79_1SndRayBase

/-!
# Node 79.1, a contact with line 1: two disc rays of a cut

`ae_pair_disc`, `ae_pair_annulus`: `N79_1Angle.H28.ae_noBranch_disc` and `ae_noBranch_annulus` with `PairGood` in place of `NoBranch`, for two angles.
`rays_pair`: almost surely every two disc rays of a cut, one of line 1 and one of line 2, whose discs meet, are along passages which are `PairGood` in
the angular field on the union of the two middle discs, with a whole number of turns too many.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric Topology

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1Plane IGBlueprint.Lib.N79_1Angle
open IGBlueprint.AnnularCut
open scoped Real

variable {q : ℝ} {a z : ℂ} {d e ε : ℝ} {a' z' : ℂ} {d' e' ε' : ℝ}

/-- Two curves of the field `w` on `X`, seen with a whole number of turns too many, are along good passages. -/
def PairOn (q : ℝ) (Tt : GraphTest) {X : Window} (c c' : ℝ) (C C' : Curve) (D D' : Set ℂ) (w : Fld X) : Prop :=
  ∃ (n : ℤ) (A B : Passage), PairGood q Tt (shift w (n * (sd q).r)) A B ∧ A.offset = -c ∧ B.offset = -c' ∧
    Along C A ∧ Along C' B ∧ (∀ t ∈ Icc (0 : ℝ) 1, C.run t ∈ pt '' D) ∧ ∀ t ∈ Icc (0 : ℝ) 1, C'.run t ∈ pt '' D'

theorem PairOn.turn {Tt : GraphTest} {X : Window} {c c' : ℝ} {C C' : Curve} {D D' : Set ℂ} {w w' : Fld X}
    (h : PairOn q Tt c c' C C' D D' w) (he : reduceField (sd q).r w = reduceField (sd q).r w') :
    PairOn q Tt c c' C C' D D' w' := by
  obtain ⟨n, A, B, h1, h2⟩ := h
  obtain ⟨j, hj⟩ := N21_2Fin.reduce_eq_iff.1 he.symm
  refine ⟨j + n, A, B, ?_, h2⟩
  rw [hj, N25_2Pin.shift_shift] at h1
  have e : ((j + n : ℤ) : ℝ) * (sd q).r = (j : ℝ) * (sd q).r + (n : ℝ) * (sd q).r := by push_cast; ring
  rw [e]
  exact h1

theorem ae_pair_disc (hq : flowing q) (h28 : PlaneGraph (sd q) ∧ ∃ G, PlaneVersion (sd q) G) {Tt : GraphTest} (hT : usualGraph q Tt)
    (c c' : ℝ) (hz : z ∈ ball a d) (h1 : d < e) (h2 : e < ε) (hz' : z' ∈ ball a' d') (h1' : d' < e') (h2' : e' < ε')
    {F : Fld (around (win (ball a e)) z) → Curve}
    (hF : Reads q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z F)
    {F' : Fld (around (win (ball a' e')) z') → Curve}
    (hF' : Reads q (win (ball a' d')) (win (ball a' e')) (win (ball a' ε')) z' F')
    {B X : Window} (hOX : win (ball a e) ≤ X) (hOX' : win (ball a' e') ≤ X) (hXB : X ≤ B)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Fld B}
    (hred : AEMeasurable (fun ω => reduceField (sd q).r (restrictField X (T ω))) P)
    (hac : P.map (fun ω => reduceField (sd q).r (restrictField X (T ω))) ≪
      (wpField (sd q).r).map fun f => f.part X)
    (hm : AEMeasurable (fun ω => moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω))) P)
    (hma : P.map (fun ω => moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω))) ≪
      dataLaw q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z)
    (hm' : AEMeasurable
      (fun ω => moveField (around (win (ball a' e')) z') z' c' (restrictField (win (ball a' e')) (T ω))) P)
    (hma' : P.map (fun ω => moveField (around (win (ball a' e')) z') z' c' (restrictField (win (ball a' e')) (T ω))) ≪
      dataLaw q (win (ball a' d')) (win (ball a' e')) (win (ball a' ε')) z') :
    ∀ᵐ ω ∂P, PairOn q Tt c c'
      ((F (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω)))).map (translate z))
      ((F' (moveField (around (win (ball a' e')) z') z' c' (restrictField (win (ball a' e')) (T ω)))).map (translate z'))
      (closedBall a d) (closedBall a' d') (restrictField X (T ω)) := by
  obtain ⟨hG, G, hGv⟩ := h28
  have hr := r_pos hq
  have hOne : (points (win (ball a e))).Nonempty :=
    ⟨z, by rw [N79_1.points_disc]; exact ball_subset_ball h1.le hz⟩
  have hOne' : (points (win (ball a' e'))).Nonempty :=
    ⟨z', by rw [N79_1.points_disc]; exact ball_subset_ball h1'.le hz'⟩
  have hXne : (points X).Nonempty := hOne.mono hOX
  have : Fact (points X).Nonempty := ⟨hXne⟩
  have hσ : (sd q).σ ≠ 0 := (show 0 < (sd q).σ from N28_4Fin.chi_pos' hq).ne'
  have hθ : ∀ c : ℝ, c / (sd q).σ * (sd q).σ = c := fun c => div_mul_cancel₀ _ hσ
  have hθ' : ∀ c : ℝ, c / (sd q).σ * chi q = c := hθ
  have hz0 : ∀ {a z : ℂ} {d : ℝ}, z ∈ ball a d → (0 : ℂ) ∈ ball (a - z) d := by
    intro a z d hz
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  set Q : Fld X → Prop := fun w => PairOn q Tt c c' (N79_1Angle.read hq hG c a z d e w) (N79_1Angle.read hq hG c' a' z' d' e' w)
    (closedBall a d) (closedBall a' d') w with hQ
  have hplane : ∀ᵐ h ∂plaw (sd q), Q (code (sd q).r X h) := by
    filter_upwards [ae_pair_plane hq hT hGv (c / (sd q).σ) (c' / (sd q).σ) z z', ae_ray hq hGv (c / (sd q).σ) z,
      ae_ray hq hGv (c' / (sd q).σ) z',
      ae_read_plane hq hG hGv (c / (sd q).σ) c (hθ c) hz h1 hXne hOX,
      ae_read_plane hq hG hGv (c' / (sd q).σ) c' (hθ c') hz' h1' hXne hOX'] with h hh n1 n2 he he'
    obtain ⟨A, B, p1, p2, p3, p4⟩ := hh
    refine PairOn.turn (w := restrictField X h) ⟨0, A, B, ?_, by rw [p2, hθ'], by rw [p3, hθ'], ?_, ?_, ?_, ?_⟩
      (N21_2Fin.reduce_rep hr _).symm
    · rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]
      exact pairGood_down le_top p1
    · rw [he]; exact (p4 _ 0).1
    · rw [he']; exact (p4 0 _).2
    · intro t ht
      have := seen_mem (e := ray G (c / (sd q).σ) z h) (n1.ridge z) (hz0 hz) (u := 0) (v := 1) le_rfl zero_lt_one le_rfl t ht
      rw [he, N79_1.around_disc]
      rwa [N1_1.part_zero_one] at this
    · intro t ht
      have := seen_mem (e := ray G (c' / (sd q).σ) z' h) (n2.ridge z') (hz0 hz') (u := 0) (v := 1) le_rfl zero_lt_one le_rfl t ht
      rw [he', N79_1.around_disc]
      rwa [N1_1.part_zero_one] at this
  have hQP : ∀ᵐ ω ∂P, Q (code (sd q).r X (T ω)) :=
    ae_transfer hr hXne hred (good hq) rfl hac hplane
  have hRa := ae_of_ae_map hm (hma.ae_le (ae_reads hq hG hz h1 h2 hF))
  have hRa' := ae_of_ae_map hm' (hma'.ae_le (ae_reads hq hG hz' h1' h2' hF'))
  filter_upwards [hQP, hRa, hRa'] with ω hω hR hR'
  have he : (F (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω)))).map (translate z) =
      N79_1Angle.read hq hG c a z d e (code (sd q).r X (T ω)) := by
    rw [hR]; unfold N79_1Angle.read
    rw [reduce_move_code hr c hXne hOne hOX hXB]
  have he' : (F' (moveField (around (win (ball a' e')) z') z' c' (restrictField (win (ball a' e')) (T ω)))).map
      (translate z') = N79_1Angle.read hq hG c' a' z' d' e' (code (sd q).r X (T ω)) := by
    rw [hR']; unfold N79_1Angle.read
    rw [reduce_move_code hr c' hXne hOne' hOX' hXB]
  rw [he, he']
  exact PairOn.turn hω (N21_2Fin.reduce_rep hr _)

theorem ae_pair_annulus (hq : flowing q) (h28 : PlaneGraph (sd q) ∧ ∃ G, PlaneVersion (sd q) G) {Tt : GraphTest} (hT : usualGraph q Tt)
    (c c' : ℝ) {N : Window} (hN : LQGMetric.ZBAdmissible N) {m β : ℂ → ℝ} {φ : ℂ → ℂ} (hm : Harmonic (points N) m)
    (hz : z ∈ ball a d) (h1 : d < e) (h2 : e < ε) (hz' : z' ∈ ball a' d') (h1' : d' < e') (h2' : e' < ε')
    (hφ : DifferentiableOn ℂ φ (ball a ε)) (hφ' : DifferentiableOn ℂ φ (ball a' ε'))
    (hi2 : InjOn φ (ball a ε ∪ ball a' ε'))
    (hmaps : MapsTo φ (ball a ε) (points N)) (hmaps' : MapsTo φ (ball a' ε') (points N))
    (hβ : Harmonic (ball a ε) β) (hβ' : Harmonic (ball a' ε') β)
    {F : Fld (around (win (ball a e)) z) → Curve}
    (hF : Reads q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z F)
    {F' : Fld (around (win (ball a' e')) z') → Curve}
    (hF' : Reads q (win (ball a' d')) (win (ball a' e')) (win (ball a' ε')) z' F') :
    ∀ᵐ h ∂gffLaw N m, PairOn q Tt c c'
      ((F (moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))).map (translate z))
      ((F' (moveField (around (win (ball a' e')) z') z' c' (pullAdd (win (ball a' e')) φ β h))).map (translate z'))
      (closedBall a d) (closedBall a' d') (pullAdd (win (ball a e ∪ ball a' e')) φ β h) := by
  have hi : InjOn φ (ball a ε) := hi2.mono subset_union_left
  have hi' : InjOn φ (ball a' ε') := hi2.mono subset_union_right
  have hmv := moved_ac hq c hN hm hz h1 h2 hφ hi hmaps hβ
  have hmv' := moved_ac hq c' hN hm hz' h1' h2' hφ' hi' hmaps' hβ'
  have hpt : ∀ (x : ℂ) (r : ℝ), points (win (ball x r)) = ball x r := N79_1.points_disc
  have hd0 : 0 < d := pos_of_mem_ball hz
  have hd0' : 0 < d' := pos_of_mem_ball hz'
  have he0 : 0 < e := hd0.trans h1
  have he0' : 0 < e' := hd0'.trans h1'
  obtain ⟨f, hef, hfε⟩ := exists_between h2
  obtain ⟨f', hef', hfε'⟩ := exists_between h2'
  have hf0 : 0 < f := he0.trans hef
  have hf0' : 0 < f' := he0'.trans hef'
  have hfar : ∀ (x : ℂ) (r : ℝ), 0 < r → ∀ U : Window, points U ⊆ ball x r → LQGMetric.ZBAdmissible U := by
    intro x r hr U hU
    have hd : Disjoint (points U) (ball (x + ((r + 1 : ℝ) : ℂ)) 1) := by
      refine Disjoint.mono_left hU (ball_disjoint_ball ?_)
      rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact N22_1.zbAdmissible_of_disjoint_ball one_pos hd
  set B : Window := win (ball a ε ∪ ball a' ε') with hBdef
  set X : Window := win (ball a e ∪ ball a' e') with hXdef
  set X'' : Window := win (ball a f ∪ ball a' f') with hX''def
  have hPB : points B = ball a ε ∪ ball a' ε' := (isOpen_ball.union isOpen_ball).interior_eq
  have hPX : points X = ball a e ∪ ball a' e' := (isOpen_ball.union isOpen_ball).interior_eq
  have hPX'' : points X'' = ball a f ∪ ball a' f' := (isOpen_ball.union isOpen_ball).interior_eq
  have hcomp : ∀ r r' s s' : ℝ, 0 < r → 0 < r' → r < s → r' < s' →
      IsCompact (closure (ball a r ∪ ball a' r')) ∧ closure (ball a r ∪ ball a' r') ⊆ ball a s ∪ ball a' s' := by
    intro r r' s s' hr hr' hrs hrs'
    rw [closure_union, closure_ball a hr.ne', closure_ball a' hr'.ne']
    exact ⟨(isCompact_closedBall a r).union (isCompact_closedBall a' r'),
      union_subset_union (closedBall_subset_ball hrs) (closedBall_subset_ball hrs')⟩
  have hX : insideCompactly X X'' := by
    unfold insideCompactly; rw [hPX, hPX'']; exact hcomp _ _ _ _ he0 he0' hef hef'
  have hX'' : insideCompactly X'' B := by
    unfold insideCompactly; rw [hPX'', hPB]; exact hcomp _ _ _ _ hf0 hf0' hfε hfε'
  have hB : LQGMetric.ZBAdmissible B := by
    have hε0 : 0 < ε := he0.trans h2
    have hε0' : 0 < ε' := he0'.trans h2'
    refine hfar a (ε + ε' + dist a' a) (by positivity) B ?_
    rw [hPB]
    refine union_subset (ball_subset_ball ?_) (ball_subset_ball' ?_)
    · linarith [dist_nonneg (x := a') (y := a)]
    · linarith
  have hφB : DifferentiableOn ℂ φ (points B) := by
    rw [hPB]; exact hφ.union_of_isOpen hφ' isOpen_ball isOpen_ball
  have hiB : InjOn φ (points B) := by rw [hPB]; exact hi2
  have hmB : MapsTo φ (points B) (points N) := by rw [hPB]; exact hmaps.union hmaps'
  have hβB : Harmonic (points B) β := by
    rw [hPB]; exact fun x hx => hx.elim (hβ x) (hβ' x)
  have hXne : (points X).Nonempty := ⟨z, by rw [hPX]; exact Or.inl (ball_subset_ball h1.le hz)⟩
  have hOX : win (ball a e) ≤ X := by
    change points _ ⊆ points _; rw [hpt, hPX]; exact subset_union_left
  have hOX' : win (ball a' e') ≤ X := by
    change points _ ⊆ points _; rw [hpt, hPX]; exact subset_union_right
  have hXB : X ≤ B := by
    change points _ ⊆ points _; rw [hPX, hPB]
    exact union_subset_union (ball_subset_ball h2.le) (ball_subset_ball h2'.le)
  have hred := red_ac (sd q) (good hq) rfl hN hB hm hX hX'' hXne hφB hiB hmB hβB
  have hres : ∀ (O : Window), O ≤ B → ∀ h : Fld N, restrictField O (pullAdd B φ β h) = pullAdd O φ β h :=
    fun O hO h => N21_2.restrictField_pullAdd hO hφB hiB hmB (N25_2.continuousOn_of_harmonic hβB) h
  have h3 := ae_pair_disc hq h28 hT c c' hz h1 h2 hz' h1' h2' hF hF' (B := B) (X := X) hOX hOX' hXB
    (P := gffLaw N m) (T := fun h => pullAdd B φ β h) hred.1 hred.2
  simp only [hres _ (hOX.trans hXB), hres _ (hOX'.trans hXB), hres _ hXB] at h3
  exact h3 hmv.1 hmv.2 hmv'.1 hmv'.2

theorem epsilon_reads (p : PairParameters) (hp : p.good) (h28 : PlaneGraph (.flow p.q 0 0)) (c z : ℂ) {d e ε : ℝ} (hz : z ∈ ball c d) (h1 : d < e)
    (h2 : e < ε) : Reads p.q (win (ball c d)) (win (ball c e)) (win (ball c ε)) z
      (Classical.epsilon (RayVersion p (win (ball c d)) (win (ball c e)) (win (ball c ε)) z)) := by
  obtain ⟨F, hFm, -, hFa⟩ := IGBlueprint.Lib.N79_1.ray_member_of_planeGraph p.q hp.1 h28 c z hz h1 h2
  exact Classical.epsilon_spec (p := RayVersion p (win (ball c d)) (win (ball c e)) (win (ball c ε)) z) ⟨F, hFm, hFa⟩

/-- The strip map is injective on the union of two small discs which meet. -/
theorem inj_two (p : PairParameters) (I : AnnularCut) (hI : I.RayFacts p) {c c' : ℂ} {ε ε' : ℝ} (h3 : 2 * ε < π) (h3' : 2 * ε' < π)
    (hs : ball c ε ⊆ I.openStrip) (hs' : ball c' ε' ⊆ I.openStrip) (hne : (ball c ε ∩ ball c' ε').Nonempty) :
    InjOn (localCoord (I.logPoint ∘ value)) (ball c ε ∪ ball c' ε') := by
  obtain ⟨w, hw, hw'⟩ := hne
  intro x hx y hy he
  have hsub : ball c ε ∪ ball c' ε' ⊆ I.openStrip := union_subset hs hs'
  refine hI.inj x (hsub hx) y (hsub hy) he ?_
  have hcc : dist c c' < ε + ε' := (dist_triangle_left c c' w).trans_lt (add_lt_add (mem_ball.1 hw) (mem_ball.1 hw'))
  have hπ := Real.pi_pos
  have hcross : ∀ a ∈ ball c ε, ∀ b ∈ ball c' ε', dist a b < 2*π := by
    intro a ha b hb
    have := dist_triangle4 a c c' b
    rw [dist_comm c' b] at this
    linarith [mem_ball.1 ha, mem_ball.1 hb]
  have key : dist x y < fullTurn := by
    unfold fullTurn
    rcases hx with hv | hv <;> rcases hy with hv' | hv'
    · linarith [dist_triangle_right x y c, mem_ball.1 hv, mem_ball.1 hv']
    · exact hcross _ hv _ hv'
    · rw [dist_comm]; exact hcross _ hv' _ hv
    · linarith [dist_triangle_right x y c', mem_ball.1 hv, mem_ball.1 hv']
  have h4 := (Complex.abs_im_le_norm (x - y)).trans_lt (show ‖x - y‖ < fullTurn by rwa [← dist_eq_norm])
  rwa [Complex.sub_im] at h4

/-- What two disc rays of a cut have in common. -/
def RayPair (p : PairParameters) (I : AnnularCut) (Tt : GraphTest) (h : Fld I.window) (i j : ℂ × ℂ × ℚ × ℚ × ℚ) : Prop :=
  PairOn p.q Tt (pathAngle p false * chi p.q) (pathAngle p true * chi p.q)
    (Root79Line2.lineOf p I h false (.inl i)) (Root79Line2.lineOf p I h true (.inl j))
    (closedBall i.1 i.2.2.1) (closedBall j.1 j.2.2.1)
    (I.angularField p h (win (ball i.1 (i.2.2.2.1 : ℝ) ∪ ball j.1 (j.2.2.2.1 : ℝ))))

theorem disc_strip (I : AnnularCut) {c : ℂ} {r : ℝ} (h : onSphere (win (ball c r)) ⊆ I.strip) : ball c r ⊆ I.openStrip := by
  intro x hx
  obtain ⟨y, hy, e⟩ := h ⟨x, by rwa [IGBlueprint.Lib.N79_1.points_disc], rfl⟩
  have : y = x := OnePoint.coe_injective e
  exact this ▸ hy

theorem ray_pair (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.RayFacts p)
    (h28 : PlaneGraph (.flow p.q 0 0) ∧ ∃ F, PlaneVersion (.flow p.q 0 0) F) {Tt : GraphTest} (hT : usualGraph p.q Tt)
    {i j : ℂ × ℂ × ℚ × ℚ × ℚ} (hi : Root79Line2.DiscOk I {z | ratPoint z} i) (hj : Root79Line2.DiscOk I {z | ratPoint z} j)
    (hne : (ball i.1 (i.2.2.2.2 : ℝ) ∩ ball j.1 (j.2.2.2.2 : ℝ)).Nonempty) : ∀ᵐ h ∂I.gaussian p, RayPair p I Tt h i j := by
  obtain ⟨c,z,δ,η,ε⟩ := i
  obtain ⟨c',z',δ',η',ε'⟩ := j
  obtain ⟨-, -, h1, h2, h3, hzV, hU⟩ := hi
  obtain ⟨-, -, h1', h2', h3', hzV', hU'⟩ := hj
  have hs := disc_strip I hU
  have hs' := disc_strip I hU'
  rw [IGBlueprint.Lib.N79_1.points_disc] at hzV hzV'
  have r1 : (δ : ℝ) < η := by exact_mod_cast h1
  have r2 : (η : ℝ) < ε := by exact_mod_cast h2
  have r1' : (δ' : ℝ) < η' := by exact_mod_cast h1'
  have r2' : (η' : ℝ) < ε' := by exact_mod_cast h2'
  exact ae_pair_annulus (q := p.q) hp.1 h28 hT (pathAngle p false*chi p.q) (pathAngle p true*chi p.q)
    (N := I.window) (m := I.physicalMean p) (φ := localCoord (I.logPoint ∘ value))
    (β := fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w)
    hI.admissible hI.mean hzV r1 r2 hzV' r1' r2' (hI.diff.mono hs) (hI.diff.mono hs')
    (inj_two p I hI h3 h3' hs hs' hne) (hI.maps.mono_left hs) (hI.maps.mono_left hs')
    (fun x hx => hI.angle x (hs hx)) (fun x hx => hI.angle x (hs' hx))
    (epsilon_reads p hp h28.1 c z hzV r1 r2) (epsilon_reads p hp h28.1 c' z' hzV' r1' r2')

/-- **Every disc ray of line 1 and every disc ray of line 2 of a cut.** -/
theorem rays_pair (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.RayFacts p)
    (h28 : PlaneGraph (.flow p.q 0 0) ∧ ∃ F, PlaneVersion (.flow p.q 0 0) F) {Tt : GraphTest} (hT : usualGraph p.q Tt) :
    ∀ᵐ h ∂I.gaussian p, ∀ i j, Root79Line2.DiscOk I {z | ratPoint z} i → Root79Line2.DiscOk I {z | ratPoint z} j →
      (ball i.1 (i.2.2.2.2 : ℝ) ∩ ball j.1 (j.2.2.2.2 : ℝ)).Nonempty → RayPair p I Tt h i j := by
  set R : Set ℂ := range (fun x : ℚ × ℚ => (x.1 : ℂ) + (x.2 : ℂ)*Complex.I) with hR
  have hRc : R.Countable := countable_range _
  set T : Set (ℂ × ℂ × ℚ × ℚ × ℚ) := R ×ˢ (R ×ˢ univ) with hT'
  have hTc : T.Countable := hRc.prod (hRc.prod countable_univ)
  have hmem : ∀ i, Root79Line2.DiscOk I {z | ratPoint z} i → i ∈ T := by
    rintro ⟨c,z,δ,η,ε⟩ h
    obtain ⟨⟨a, b, hc⟩, ⟨a', b', hz⟩, -⟩ := h
    exact ⟨⟨(a, b), hc.symm⟩, ⟨(a', b'), hz.symm⟩, mem_univ _⟩
  have H : ∀ᵐ h ∂I.gaussian p, ∀ i ∈ T, ∀ j ∈ T, Root79Line2.DiscOk I {z | ratPoint z} i → Root79Line2.DiscOk I {z | ratPoint z} j →
      (ball i.1 (i.2.2.2.2 : ℝ) ∩ ball j.1 (j.2.2.2.2 : ℝ)).Nonempty → RayPair p I Tt h i j := by
    refine (ae_ball_iff hTc).2 fun i _ => (ae_ball_iff hTc).2 fun j _ => ?_
    by_cases hok : (Root79Line2.DiscOk I {z | ratPoint z} i ∧ Root79Line2.DiscOk I {z | ratPoint z} j) ∧
        (ball i.1 (i.2.2.2.2 : ℝ) ∩ ball j.1 (j.2.2.2.2 : ℝ)).Nonempty
    · filter_upwards [ray_pair p I hp hI h28 hT hok.1.1 hok.1.2 hok.2] with h hh _ _ _
      exact hh
    · exact Eventually.of_forall fun h hi hj hne => absurd ⟨⟨hi, hj⟩, hne⟩ hok
  filter_upwards [H] with h hh i j hi hj hne
  exact hh i (hmem i hi) j (hmem j hj) hi hj hne

end IGBlueprint.Lib.N79_1Dlm
