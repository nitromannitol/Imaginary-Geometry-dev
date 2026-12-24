import IGBlueprint.Lib.P6bVisits
import IGBlueprint.Lib.N35_1Interpolate

/-! The compact complement case: the growth is read from the lines, so the two samples have the
same growth. A label is visited if and only if its line escapes and the escaping labels before it
stay in one compact part of the inverted domain; the order of the visits is read from the lines;
and the visit times are dense, so two curves with these readings differ only by the clock. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.P6b
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_1

/-- The labels which the lines `Y` and the order `lt` say are visited. -/
private def Seen (U : Window) (a : ℂ) (w : ℕ → ℂ) (Y : ℕ → OpenPath) (lt : ℕ → ℕ → Prop)
    (i : ℕ) : Prop :=
  Esc U a Y i ∧ ∃ K : Set ℂ, IsCompact K ∧ K ⊆ dt U a ∧
    ∀ j, Esc U a Y j → j = i ∨ lt j i → push a (w j) ∈ K

/-- The readings of a growth. -/
private structure Reads (U : Window) (a : ℂ) (w : ℕ → ℂ) (Y : ℕ → OpenPath)
    (lt : ℕ → ℕ → Prop) (X : Ray) : Prop where
  visited : ∀ i, (∃ t, At U a w X i t) ↔ Seen U a w Y lt i
  order : ∀ i j s t, At U a w X i s → At U a w X j t → (s < t ↔ lt i j)
  dense : ∀ s t, s < t → Ray.live (Dt U a) X t → ∃ i u, s < u ∧ u < t ∧ At U a w X i u
  consistent : Ray.consistent (exhauster (Dt U a)) X
  admissible : ∀ n, (X n).admissibleTo ((X n).exitTime (exhauster (Dt U a) n))

/-- Two growths with the same readings have the same code. -/
private theorem code_eq_of_reads (h2 : GrowthStmt) {U : Window} {a : ℂ} {m : ℂ → ℝ}
    (hd : Dom U m a) {w : ℕ → ℂ} {Y : ℕ → OpenPath} {lt : ℕ → ℕ → Prop} {X X' : Ray}
    (h : Reads U a w Y lt X) (h' : Reads U a w Y lt X') :
    Ray.code (Dt U a) X = Ray.code (Dt U a) X' := by
  obtain ⟨hex, -, hpath⟩ := h2 U a m hd
  obtain ⟨hvis, hord, hdn, hc, ha⟩ := h
  obtain ⟨hvis', hord', hdn', hc', ha'⟩ := h'
  have hatp : ∀ (Z : Ray), Ray.consistent (exhauster (Dt U a)) Z →
      (∀ n, (Z n).admissibleTo ((Z n).exitTime (exhauster (Dt U a) n))) →
      ∀ n s, s ≤ Ray.endTime (Dt U a) Z n → Ray.atPoint (Dt U a) 0 Z s = (Z n).η s :=
    fun Z hZ hZa => (hpath Z hZ hZa).2.1
  have hinc : ∀ (Z : Ray), Ray.consistent (exhauster (Dt U a)) Z →
      (∀ n, (Z n).admissibleTo ((Z n).exitTime (exhauster (Dt U a) n))) →
      ∀ t, Ray.live (Dt U a) Z t → ∃ t', t < t' ∧ Ray.live (Dt U a) Z t' := by
    intro Z hZ hZa t ⟨n, hn⟩
    have hstep := (hpath Z hZ hZa).1 n (n+1) (Nat.le_succ n)
    refine ⟨_, hn.trans_lt (lt_of_le_of_ne hstep.1 fun heq => ?_), n+1, le_rfl⟩
    have hin : (Z n).η (Ray.endTime (Dt U a) Z n) ∈
        closure (points (exhauster (Dt U a) n)) := by
      have hw : ContinuousWithinAt (Z n).η (Iio (Ray.endTime (Dt U a) Z n))
          (Ray.endTime (Dt U a) Z n) :=
        ((hZa n).1.2.2.1 _ self_mem_Iic).mono fun u hu => (show u < _ from hu).le
      have h1 := hw.mem_closure_image
        (show Ray.endTime (Dt U a) Z n ∈ closure (Iio (Ray.endTime (Dt U a) Z n)) by
          rw [closure_Iio]; exact self_mem_Iic)
      refine closure_mono ?_ h1
      rintro _ ⟨u, hu, rfl⟩
      exact (hZ n).1.2.1 u hu
    have h2 := (hex.1 n).2.2 hin
    rw [hstep.2 _ le_rfl, heq] at h2
    exact (hZ (n+1)).1.1 h2
  have hdown : ∀ (Z : Ray) (s t : ℝ), s ≤ t → Ray.live (Dt U a) Z t → Ray.live (Dt U a) Z s :=
    fun Z s t hst ⟨n, hn⟩ => ⟨n, hst.trans hn⟩
  have hcont : ∀ (Z : Ray), Ray.consistent (exhauster (Dt U a)) Z →
      (∀ n, (Z n).admissibleTo ((Z n).exitTime (exhauster (Dt U a) n))) →
      ∀ t, Ray.live (Dt U a) Z t → ContinuousOn (Ray.atPoint (Dt U a) 0 Z) (Iic t) := by
    intro Z hZ hZa t ⟨n, hn⟩
    exact (((hZa n).1.2.2.1).mono (Iic_subset_Iic.2 hn)).congr
      fun s hs => hatp Z hZ hZa n s ((mem_Iic.1 hs).trans hn)
  set M : ℝ → ℝ → Prop := fun t s => ∃ i, At U a w X i t ∧ At U a w X' i s with hMdef
  have hM : Matching351 (Ray.live (Dt U a) X) (Ray.live (Dt U a) X') M := by
    refine ⟨fun t s ⟨i, h1, h2⟩ => ⟨h1.1, h2.1⟩, ?_, ?_, ?_, hdown X, hdown X',
      hinc X hc ha, hinc X' hc' ha'⟩
    · rintro t s t' s' ⟨i, h1, h2⟩ ⟨j, h3, h4⟩
      exact (hord i j t t' h1 h3).trans (hord' i j s s' h2 h4).symm
    · intro s t hst ht
      obtain ⟨i, u, h1, h2, hi⟩ := hdn s t hst ht
      obtain ⟨v, hv⟩ := (hvis' i).2 ((hvis i).1 ⟨u, hi⟩)
      exact ⟨u, v, h1, h2, i, hi, hv⟩
    · intro s t hst ht
      obtain ⟨i, v, h1, h2, hi⟩ := hdn' s t hst ht
      obtain ⟨u, hu⟩ := (hvis i).2 ((hvis' i).1 ⟨v, hi⟩)
      exact ⟨u, v, h1, h2, i, hu, hi⟩
  have hval : ∀ t, Ray.live (Dt U a) X t →
      Ray.atPoint (Dt U a) 0 X t = Ray.atPoint (Dt U a) 0 X' (cut351 M t) := by
    intro t ht
    refine hM.eq_cut (hcont X hc ha) (hcont X' hc' ha') (fun u v ⟨i, h1, h2⟩ => ?_) ht
    rw [h1.2, h2.2]
  funext n
  set T := Ray.endTime (Dt U a) X n with hT
  set T' := Ray.endTime (Dt U a) X' n with hT'
  set g := cut351 (fun s t => M t s) with hg
  have hTl : Ray.live (Dt U a) X T := ⟨n, le_rfl⟩
  have hfl : Ray.live (Dt U a) X' (cut351 M T) := hM.cut_live hTl
  have hgf : g (cut351 M T) = T := hM.swap.cut_cut hTl
  have hback : ∀ v, v ≤ cut351 M T → g v ≤ T ∧ cut351 M (g v) = v := by
    intro v hv
    refine ⟨?_, hM.cut_cut (hdown X' v _ hv hfl)⟩
    rcases lt_or_eq_of_le hv with h | h
    · exact hgf ▸ (hM.swap.cut_lt h hfl).le
    · rw [h, hgf]
  have hin : ∀ v < cut351 M T,
      Ray.atPoint (Dt U a) 0 X' v ∈ points (exhauster (Dt U a) n) := by
    intro v hv
    have hlt : g v < T := hgf ▸ hM.swap.cut_lt hv hfl
    have h := hval (g v) (hdown X _ T hlt.le hTl)
    rw [(hback v hv.le).2] at h
    rw [← h, hatp X hc ha n _ hlt.le]
    exact (hc n).1.2.1 _ hlt
  have hout : Ray.atPoint (Dt U a) 0 X' (cut351 M T) ∉ points (exhauster (Dt U a) n) := by
    rw [← hval T hTl, hatp X hc ha n _ le_rfl]
    exact (hc n).1.1
  have hexit : cut351 M T = T' := by
    rcases lt_trichotomy (cut351 M T) T' with h | h | h
    · refine absurd ?_ hout
      rw [hatp X' hc' ha' n _ h.le]
      exact (hc' n).1.2.1 _ h
    · exact h
    · have h1 := hin T' h
      rw [hatp X' hc' ha' n _ le_rfl] at h1
      exact absurd h1 (hc' n).1.1
  show (X n).prefixTo T = (X' n).prefixTo T'
  refine prefixTo_eq (f := cut351 M) (g := g) (ha' n).1.2.2.1 (ha' n).1.1
    (fun s hs => hexit ▸ hM.cut_lt hs hTl) hexit
    (fun s t hst ht => hM.cut_lt hst (hdown X t T ht hTl)) (fun v hv => hback v (hexit ▸ hv))
    fun s hs => ?_
  have h := hval s (hdown X s T hs hTl)
  have hs' : cut351 M s ≤ T' := by
    rcases lt_or_eq_of_le hs with h1 | h1
    · exact hexit ▸ (hM.cut_lt h1 hTl).le
    · rw [h1, hexit]
  rwa [hatp X hc ha n _ hs, hatp X' hc' ha' n _ hs'] at h

/-- A growth with the properties of a growth of a pair has the readings. -/
private theorem reads_of (h2 : GrowthStmt) {U : Window} {a : ℂ} {m : ℂ → ℝ} (hd : Dom U m a)
    {w : ℕ → ℂ} {Y : ℕ → OpenPath} {φ : ℕ → ℕ → Prop} {X : Ray}
    (hc : Ray.consistent (exhauster (Dt U a)) X)
    (ha : ∀ n, (X n).admissibleTo ((X n).exitTime (exhauster (Dt U a) n)))
    (hstay : ∀ i t, At U a w X i t → Esc U a Y i)
    (honce : ∀ i s t, At U a w X i s → At U a w X i t → s = t)
    (hdense : ∀ s t, s < t → Ray.live (Dt U a) X t → ∃ i u, s < u ∧ u < t ∧ At U a w X i u)
    (hφ : ∀ i j, i ≠ j → Esc U a Y i → Esc U a Y j →
      ((∃ t, At U a w X i t) ∨ (∃ t, At U a w X j t)) → (φ i j ↔ First U a w X i j)) :
    Reads U a w Y (fun i j => i ≠ j ∧ φ i j) X := by
  obtain ⟨-, -, hpath⟩ := h2 U a m hd
  obtain ⟨-, hatp, hcomp, hleave⟩ := hpath X hc ha
  refine ⟨fun i => ⟨fun ⟨t, ht⟩ => ?_, fun ⟨hEi, K, hK, hKd, hbefore⟩ => ?_⟩,
    fun i j s t hs ht => ?_, hdense, hc, ha⟩
  · obtain ⟨n, hn⟩ := ht.1
    obtain ⟨K, hK, hKd, hin⟩ := hcomp n
    have hEi := hstay i t ht
    refine ⟨hEi, K, hK, hKd, fun j hEj hj => ?_⟩
    rcases hj with rfl | ⟨hji, hφji⟩
    · exact ht.2 ▸ hin t hn
    · obtain ⟨s, hs, hfirst⟩ := (hφ j i hji hEj hEi (Or.inr ⟨t, ht⟩)).1 hφji
      have hst : s < t := lt_of_not_ge fun h => hfirst t h ht
      exact hs.2 ▸ hin s (hst.le.trans hn)
  · by_contra hnever
    obtain ⟨n, u₀, hu₀, hout⟩ := hleave K hK hKd
    obtain ⟨j, u, h1, h3, hj⟩ := hdense u₀ _ hu₀ ⟨n, le_rfl⟩
    have hEj := hstay j u hj
    have hji : j ≠ i := by
      rintro rfl
      exact hnever ⟨u, hj⟩
    have hφji : φ j i := (hφ j i hji hEj hEi (Or.inl ⟨u, hj⟩)).2
      ⟨u, hj, fun t _ ht => hnever ⟨t, ht⟩⟩
    exact hout u h1 h3.le (hj.2.symm ▸ hbefore j hEj (Or.inr ⟨hji, hφji⟩))
  · by_cases hij : i = j
    · subst hij
      rw [honce i s t hs ht]
      exact ⟨fun h => absurd h (lt_irrefl t), fun h => absurd rfl h.1⟩
    · have hfirst : First U a w X i j ↔ s < t := by
        constructor
        · rintro ⟨s', hs', h⟩
          rw [honce i s' s hs' hs] at h
          exact lt_of_not_ge fun hle => h t hle ht
        · exact fun hst => ⟨s, hs, fun t' ht' hj =>
            absurd (honce j t' t hj ht) (ht'.trans_lt hst).ne⟩
      have h := hφ i j hij (hstay i s hs) (hstay j t ht) (Or.inl ⟨s, hs⟩)
      rw [hfirst] at h
      exact ⟨fun hst => ⟨hij, h.2 hst⟩, fun hlt => h.1 hlt.2⟩

/-- The two growths have the same code, if each visits every label once and at a dense set of
times. -/
theorem same_of_visits (h2 : GrowthStmt) (h5 : OrderStmt) (h6 : StayStmt)
    (honce : ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ}
      {P : Measure Ω} {z w : ℕ → ℂ} {A B : View U a Ω}, Pair P m θ z w A B →
      ∀ C : View U a Ω, Law P m θ z w C → ∀ᵐ x ∂P, ∀ i s t,
        At U a w (C.growth x) i s → At U a w (C.growth x) i t → s = t)
    (hdense : ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ}
      {P : Measure Ω} {z w : ℕ → ℂ} {A B : View U a Ω}, Pair P m θ z w A B →
      ∀ C : View U a Ω, Law P m θ z w C → ∀ᵐ x ∂P, ∀ s t, s < t →
        Ray.live (Dt U a) (C.growth x) t → ∃ i u, s < u ∧ u < t ∧ At U a w (C.growth x) i u) :
    SameStmt := by
  intro Ω _ U a m θ P z w A B d
  obtain ⟨-, hgrow, -⟩ := h2 U a m d.dom
  obtain ⟨φ, hφ⟩ := h5 d
  filter_upwards [d.extra, hgrow (shift351 θ) d.l.2.1, hgrow (shift351 θ) d.r.2.1,
    h6 d A d.l, h6 d B d.r, honce d A d.l, honce d B d.r, hdense d A d.l, hdense d B d.r,
    hφ A d.l, hφ B d.r] with x hx hA hB sA sB oA oB dA dB fA fB
  rw [← hx] at sB fB
  exact code_eq_of_reads h2 d.dom (reads_of h2 d.dom hA.1 hA.2 sA oA dA fA)
    (reads_of h2 d.dom hB.1 hB.2 sB oB dB fB)

/-- **S7.** The growths of the two samples have the same code. -/
theorem sameStmt (h1 : DomainStmt) (h2 : GrowthStmt) (h5 : OrderStmt) (h6 : StayStmt) :
    SameStmt :=
  same_of_visits h2 h5 h6 (fun d C hC => visit_once h1 h2 d C hC)
    (fun d C hC => visit_dense h1 h2 d C hC)

end IGBlueprint.Lib.P6b
