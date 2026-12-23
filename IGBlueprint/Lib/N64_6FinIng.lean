import IGBlueprint.Lib.N64_6FinInn
import IGBlueprint.Lib.N57_2FinInC

/-!
# Node 64.6, step `InnerGraphStep`: the graphs in the intrinsic disks

`cells_ae`: almost surely each disk has a valid critical cell which draws the piece of the path. `innerGraphStep`: this for the root word, and by the
law of the unsigned field after the fusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (pre_of_ordered)
open IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N57_2Fin (Jc Gc Gd)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)

variable {K : ℝ} {C : Chamber} {u : ℂ} {w : Word} {d : RoundCell}

/-- **The graphs in the cells, for almost every field.** -/
theorem cells_ae (hK : narrow K) (hu : u ∈ H) (hP : Plain K w u) (hZ : AEMeasurable (geometricBanks K w u) (w.field K))
    (hX : AEMeasurable (fullLift K w u) (w.field K)) (hF : ∀ᵐ g ∂w.field K, Fine u (geometricBanks K w u g) (fullLift K w u g))
    (hC : properProduct K w u) : ∀ᵐ g ∂w.field K, ∀ C ∈ (geometricBanks K w u g).disks,
      ∃ R : RoundCell, R.coverValid K w u (geometricBanks K w u g) C ∧ criticalDisk K R ∧ tracesGap R K u C (fullLift K w u g) g := by
  have hprob : IsProbabilityMeasure (w.field K) := N15_8Fin.isProb_field K w
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := (w.field K).nonempty_of_neZero
  obtain ⟨b, hb⟩ := common K w u
  obtain ⟨κ, hG, hκ⟩ := hC
  obtain ⟨L, hL, hKL, -⟩ := N1_1.map_pair_eq_compProd hG
  set Z := geometricBanks K w u
  set X := fullLift K w u
  set Z0 := hZ.mk Z
  set X0 := hX.mk X
  have hZ0 : Measurable Z0 := hZ.measurable_mk
  have hX0 : Measurable X0 := hX.measurable_mk
  -- the good banks
  have f1 : ∀ᵐ x ∂(w.field K).map Z, ∀ᵐ y ∂κ x, Z0 y = x := fib_pair hG (S := {q | Z0 q.2 = q.1})
    (measurableSet_eq_fun (hZ0.comp measurable_snd) measurable_fst) (hZ.ae_eq_mk.mono fun g hg => hg.symm)
  have f2 := N61_2Fin.ae_fib hG hF
  have f3 := N61_2Fin.ae_fib hG hX.ae_eq_mk
  have f4 := N61_2Fin.ae_fib hG hZ.ae_eq_mk
  have hgood : ∀ᵐ x ∂(w.field K).map Z, ∃ Y, Fine u x Y := by
    filter_upwards [f1, f2, f4, hG.2.2.2.1] with x a1 a2 a3 a4
    obtain ⟨y, b1, b2, b3⟩ := (a1.and (a2.and a3)).exists
    exact ⟨X y, by rw [← b1]; exact (show Z y = Z0 y from b3) ▸ b2⟩
  obtain ⟨A, hA1, hA, hA2⟩ := hgood.exists_measurable_mem
  have hAo : ∀ x ∈ A, ∀ n c, ChtRel (x .left) (x .right) n c → Okc u c := fun x hx n c hc => by
    obtain ⟨Y, hY⟩ := hA2 x hx
    exact okc_of (fun s => (hY.ord.1 s).1) hY.inj hu hc
  have hU := um_draw (K := K) hu hZ0 hX0 L hA hAo (Jc K) (b.innerWord K)
  have hT : ∀ᵐ g ∂w.field K, g ∉ {g | ∀ n, ∀ c, (Z0 g ∈ A ∧ ChtRel (Z0 g .left) (Z0 g .right) n c ∧ Nrm n c) →
      (L (Z0 g)).map (Cfl K u c) = Jc K → Pcd K u (b.innerWord K) X0 g c}ᶜ := by
    refine N61_2Fin.null_fib hG (hU _ inferInstance).compl ?_
    filter_upwards [hκ, hKL, f1, f3, hA1] with x ⟨e, he⟩ a1 a2 a3 a4
    obtain ⟨Y, hY⟩ := hA2 x a4
    filter_upwards [draw_law hK hu hP hb he hY a3, a2] with g b1 b2
    refine not_not_intro ?_
    show ∀ n, ∀ c, _
    rw [b2, a1]
    exact fun n c h => b1 n c h.2
  have g1 : ∀ᵐ g ∂w.field K, (∃ e, coverGraphs K w u (Z g) e (κ (Z g))) ∧ L (Z g) = κ (Z g) ∧ Z g ∈ A :=
    ae_of_ae_map hZ (hκ.and (hKL.and hA1))
  filter_upwards [hT, g1, hZ.ae_eq_mk, hX.ae_eq_mk, hF] with g t1 ⟨⟨e, he⟩, t2, t3⟩ t4 t5 t6 C hC
  have t1' := not_not.1 t1
  have hZ' : Z0 g = Z g := t4.symm
  change ∀ n, ∀ c, _ at t1'
  rw [hZ', t2] at t1'
  obtain ⟨k1, k2, k3, -⟩ := cells_law hK hu hP hb he hC
  have hv : (e C).coverValid K w u (Z g) C := (he.1.1 _ hC).1
  obtain ⟨n, c, hc, hn, hcC, har⟩ := code_ex t6.ord t6.start (t6.disk C hC) hC hv
  have hs : ∀ s, (Z g s).Simple := fun s => (t6.ord.1 s).1
  subst hcC
  have hE := Cfl_eq hs t6.disk t6.inj hu hc hn hv 0 fun z hz => by rw [har z hz]; simp
  have hE' : ∀ g', Cfl K u c g' = (e c.cham).coverField K u g' := fun g' => by
    rw [hE g']; simp only [Int.cast_zero, zero_mul, mul_zero]; exact N21_2.shift_zero_window _
  obtain ⟨p1, p2⟩ := t1' n c ⟨t3, hc, hn⟩ (by rw [show Cfl K u c = (e c.cham).coverField K u from funext hE']; exact k3.2)
  refine ⟨comm b (e c.cham), k1, k2, ?_⟩
  rw [mapOn_eq p2, hE' g] at p1
  rw [hE' g] at p2
  obtain ⟨j1, -, -⟩ := code_same hs t6.disk hc hn hv
  show c.cham.piece (X g) = (jointGraph ((K, b.innerWord K), (e c.cham).coverField K u g)).map ((e c.cham).f ∘ exchange)
  rw [t5]
  exact p1.trans (N60_4Fin.map_congr fun x hx => j1 (N17_2Raw.mapsTo_exchange (p2 hx)))

/-- **The step `InnerGraphStep`.** -/
theorem innerGraphStep (h35 : Open35_3) (h57 : N57_2Fin.Statement) (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      ((intrinsic d).encloses (Y d) ∧ (Y d).start = pole ∧ (Y d).finish = pt 0) ∧ InnerGraphs d := by
  have hI : Complex.I ∈ H := show (0:ℝ) < Complex.I.im by simp
  have eI : -Complex.I⁻¹ = Complex.I := by simp
  refine N57_2Fin.avg_ae h35 hK hw hu (R := fun s h =>
    ((rootBanks K s Complex.I h).encloses (fullLift K (s.rootWord K) Complex.I (rootSigned K 0 h)) ∧
      (fullLift K (s.rootWord K) Complex.I (rootSigned K 0 h)).start = pole ∧ (fullLift K (s.rootWord K) Complex.I (rootSigned K 0 h)).finish = pt 0) ∧
    ∀ B ∈ (rootBanks K s Complex.I h).disks, ∃ R : RoundCell, R.coverValid K (s.rootWord K) Complex.I (rootBanks K s Complex.I h) B ∧
      criticalDisk K R ∧ tracesGap R K Complex.I B (fullLift K (s.rootWord K) Complex.I (rootSigned K 0 h)) (rootSigned K 0 h)) fun s => ?_
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := ((h57 K hK).1 s Complex.I hI)
  rw [eI] at h1
  obtain ⟨⟨l1, l2, l3⟩, h4, -⟩ := h1
  have hF : ∀ᵐ g ∂(s.rootWord K).field K, Fine Complex.I (geometricBanks K (s.rootWord K) Complex.I g) (fullLift K (s.rootWord K) Complex.I g) := by
    filter_upwards [l3] with g ⟨a, _⟩
    exact ⟨a.2.2.2.2.1.1, a.1.2.1, a.2.2.2.2.1.2.2.2, a.2.2.2.2.2.2.1⟩
  have h5 := cells_ae hK hI (fun d hd hc => root_empty hK s hd hc) l1 l2 hF h4
  have h6 := h5.and l3
  rw [← h2.2] at h6
  filter_upwards [ae_of_ae_map h2.1 h6] with h ⟨a1, a2, _⟩
  have eb : rootBanks K s Complex.I h = geometricBanks K (s.rootWord K) Complex.I (rootSigned K 0 h) := by
    show geometricBanks K (s.rootWord K) (-Complex.I⁻¹) (rootSigned K 0 h) = _
    rw [eI]
  rw [eb]
  exact ⟨⟨a2.2.2.2.2.1, a2.1.2.1, a2.2.1⟩, a1⟩

end IGBlueprint.Lib.N64_6Fin
