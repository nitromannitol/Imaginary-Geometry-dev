import IGBlueprint.Lib.N13_2FinSC

/-!
# Node 13.2: curves that follow a list of sets

`Trk l c`: the curve `c` is a join of nontrivial pieces, one in each set of the list `l`. Such curves can be lifted by
charts and pushed (`Trk.lift`, `Trk.push`); two curves that follow the same list of small sets are close
(`Trk.close`). `restart_pos`: positivity through the restart at the first visit of a closed set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N7_3Fin (trace_join simple_join map_facts start_mem finish_mem)
open IGBlueprint.Lib.N42_1Fin (start_join finish_join)
open IGBlueprint.Lib.N8_2Fin (join_assoc' map_join')

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The curve `c` follows the list of sets: it is a join of nontrivial pieces, one in each set. -/
def Trk : List (Set Sph) → Curve → Prop
  | [], _ => False
  | V :: l, c => c.start ≠ c.finish ∧ ((l = [] ∧ c.trace ⊆ V) ∨
      ∃ a b : Curve, a.finish = b.start ∧ c = a.join b ∧ a.start ≠ a.finish ∧ a.trace ⊆ V ∧ Trk l b)

variable {l : List (Set Sph)} {V : Set Sph} {a b c : Curve}

theorem Trk.ne (h : Trk l c) : c.start ≠ c.finish := by
  cases l with
  | nil => exact h.elim
  | cons V l => exact h.1

theorem Trk.sub : ∀ {l : List (Set Sph)} {c : Curve}, Trk l c → ∀ {Q : Set Sph}, (∀ V ∈ l, V ⊆ Q) → c.trace ⊆ Q
  | [], _, h, _, _ => h.elim
  | V :: l, c, h, Q, hQ => by
    rcases h.2 with ⟨-, h2⟩ | ⟨a, b, hab, rfl, -, ha, hb⟩
    · exact h2.trans (hQ V (by simp))
    · rw [trace_join hab]
      exact union_subset (ha.trans (hQ V (by simp))) (hb.sub fun V hV => hQ V (by simp [hV]))

theorem Trk.cons (hab : a.finish = b.start) (h1 : a.start ≠ a.finish) (ha : a.trace ⊆ V) (hb : Trk l b)
    (h2 : a.start ≠ b.finish) : Trk (V :: l) (a.join b) :=
  ⟨by rw [start_join hab, finish_join hab]; exact h2, Or.inr ⟨a, b, hab, rfl, h1, ha, hb⟩⟩

theorem Trk.prepend (ha : a.trace ⊆ V) (hac : a.finish = c.start) (hs : a.start ∉ c.trace) (h : Trk (V :: l) c) :
    Trk (V :: l) (a.join c) := by
  refine ⟨?_, ?_⟩
  · rw [start_join hac, finish_join hac]
    exact fun e => hs (e ▸ finish_mem c)
  rcases h.2 with ⟨h1, h2⟩ | ⟨a', b, hab, rfl, h1, ha', hb⟩
  · exact Or.inl ⟨h1, by rw [trace_join hac]; exact union_subset ha h2⟩
  · rw [start_join hab] at hac
    rw [trace_join hab] at hs
    refine Or.inr ⟨a.join a', b, by rw [finish_join hac, hab], (join_assoc' hac hab).symm, ?_, ?_, hb⟩
    · rw [start_join hac, finish_join hac]
      exact fun e => hs (Or.inl (e ▸ finish_mem a'))
    · rw [trace_join hac]; exact union_subset ha ha'

theorem Trk.snoc : ∀ {l : List (Set Sph)} {c q : Curve}, Trk l c → c.finish = q.start → q.start ≠ q.finish →
    q.finish ∉ c.trace → q.trace ⊆ V → Trk (l ++ [V]) (c.join q)
  | [], _, _, h, _, _, _, _ => h.elim
  | W :: l, c, q, h, hcq, hq, hn, hqV => by
    have h0 : c.start ≠ q.finish := fun e => hn (e ▸ start_mem c)
    have hqT : Trk [V] q := ⟨hq, Or.inl ⟨rfl, hqV⟩⟩
    rcases h.2 with ⟨rfl, h2⟩ | ⟨a, b, hab, rfl, h1, ha, hb⟩
    · exact Trk.cons hcq h.1 h2 hqT h0
    · rw [finish_join hab] at hcq
      rw [trace_join hab] at hn
      rw [join_assoc' hab hcq]
      refine Trk.cons (l := l ++ [V]) (by rw [start_join hcq]; exact hab) h1 ha
        (hb.snoc hcq hq (fun h => hn (Or.inr h)) hqV) ?_
      rw [finish_join hcq]
      rwa [start_join hab] at h0

/-! ### Charts -/

/-- An open set of the sphere that reads as `V` through `f` on the closed half-plane. -/
def pull (f : SphereMap) (V : Set Sph) : Set Sph :=
  Classical.epsilon fun U => IsOpen U ∧ closure half ∩ f ⁻¹' V = closure half ∩ U

theorem pull_spec {f : SphereMap} (hf : ContinuousOn f (closure half)) {V : Set Sph} (hV : IsOpen V) :
    IsOpen (pull f V) ∧ ∀ p ∈ closure half, p ∈ pull f V ↔ f p ∈ V := by
  have h := Classical.epsilon_spec (p := fun U => IsOpen U ∧ closure half ∩ f ⁻¹' V = closure half ∩ U) (by
    obtain ⟨U, hU, e⟩ := (continuousOn_iff'.1 hf) V hV
    exact ⟨U, hU, by rw [inter_comm, e, inter_comm]⟩)
  refine ⟨h.1, fun p hp => ?_⟩
  have h2 := Set.ext_iff.1 h.2 p
  exact ⟨fun hq => (h2.2 ⟨hp, hq⟩).2, fun hq => (h2.1 ⟨hp, hq⟩).2⟩

/-- **Following in the image.** -/
theorem Trk.push {f : SphereMap} (hf : Fine f) : ∀ {l : List (Set Sph)} {c : Curve}, (∀ V ∈ l, IsOpen V) →
    c.trace ⊆ kor → Trk (l.map (pull f)) c → Trk l (c.map f)
  | [], _, _, _, h => h.elim
  | V :: l, c, ho, hc, h => by
    have hV := pull_spec hf.cont (ho V (by simp))
    have key : ∀ {d : Curve}, d.trace ⊆ kor → d.start ≠ d.finish → (d.map f).start ≠ (d.map f).finish :=
      fun {d} hd hne => by
        obtain ⟨m1, m2, -⟩ := map_facts (hd.trans kor_shut) hf.cont
        rw [m1, m2]
        exact fun e => hne (hf.sg _ (kor_shut (hd (start_mem d))) _ (hd (finish_mem d)) e)
    have hin : ∀ {d : Curve}, d.trace ⊆ kor → d.trace ⊆ pull f V → (d.map f).trace ⊆ V := fun {d} hd hdV => by
      rw [(map_facts (hd.trans kor_shut) hf.cont).2.2]
      rintro _ ⟨p, hp, rfl⟩
      exact (hV.2 p (kor_shut (hd hp))).1 (hdV hp)
    refine ⟨key hc h.1, ?_⟩
    rcases h.2 with ⟨h1, h2⟩ | ⟨a, b, hab, rfl, h1, ha, hb⟩
    · exact Or.inl ⟨List.map_eq_nil_iff.1 h1, hin hc h2⟩
    · rw [trace_join hab] at hc
      have hca := subset_union_left.trans hc
      have hcb := subset_union_right.trans hc
      refine Or.inr ⟨a.map f, b.map f, ?_, map_join' hab (hca.trans kor_shut) (hcb.trans kor_shut) hf.cont,
        key hca h1, hin hca ha, hb.push hf (fun V hV => ho V (by simp [hV])) hcb⟩
      rw [(map_facts (hca.trans kor_shut) hf.cont).2.1, (map_facts (hcb.trans kor_shut) hf.cont).1, hab]

/-- **Following before the chart.** -/
theorem Trk.lift {f : SphereMap} (hf : Fine f) : ∀ {l : List (Set Sph)} {c : Curve}, (∀ V ∈ l, IsOpen V) →
    c.trace ⊆ kor → Trk l (c.map f) → Trk (l.map (pull f)) c
  | [], _, _, _, h => h.elim
  | V :: l, c, ho, hc, h => by
    have hV := pull_spec hf.cont (ho V (by simp))
    have hin : ∀ {d : Curve}, d.trace ⊆ kor → (d.map f).trace ⊆ V → d.trace ⊆ pull f V := fun {d} hd hdV p hp => by
      refine (hV.2 p (kor_shut (hd hp))).2 (hdV ?_)
      rw [(map_facts (hd.trans kor_shut) hf.cont).2.2]
      exact ⟨p, hp, rfl⟩
    have hm := map_facts (hc.trans kor_shut) hf.cont
    refine ⟨fun e => h.1 (by rw [hm.1, hm.2.1, e]), ?_⟩
    rcases h.2 with ⟨h1, h2⟩ | ⟨a, b, hab, e, h1, ha, hb⟩
    · exact Or.inl ⟨by rw [h1]; rfl, hin hc h2⟩
    · have ht : (c.map f).trace ⊆ f '' kor := by rw [hm.2.2]; exact image_mono hc
      have h3 := ht
      rw [e, trace_join hab] at h3
      obtain ⟨a1, a2, a3, a4, -⟩ := hf.lift (subset_union_left.trans h3)
      obtain ⟨b1, b2, b3, b4, -⟩ := hf.lift (subset_union_right.trans h3)
      set a' := a.map (InverseOn f (closure half))
      set b' := b.map (InverseOn f (closure half))
      have hab' : a'.finish = b'.start :=
        hf.sg _ (kor_shut (a1 (finish_mem a'))) _ (b1 (start_mem b')) (by rw [a4, b3, hab])
      have hk : (a'.join b').trace ⊆ kor := by rw [trace_join hab']; exact union_subset a1 b1
      have e1 : (a'.join b').map f = c.map f := by
        rw [map_join' hab' (a1.trans kor_shut) (b1.trans kor_shut) hf.cont, a2, b2, e]
      have e2 : c = a'.join b' := by
        rw [← hf.lift_map hc, ← e1, hf.lift_map hk]
      refine Or.inr ⟨a', b', hab', e2, fun e3 => h1 ?_, hin a1 (by rw [a2]; exact ha),
        Trk.lift hf (fun V hV => ho V (by simp [hV])) b1 (by rw [b2]; exact hb)⟩
      rw [← a3, ← a4, e3]

/-! ### The end of a curve that follows a list -/

theorem split_simple (hc : c.Simple) {u θ : ℝ} (hu : 0 ≤ u) (h1 : u < θ) (h2 : θ < 1) :
    (c.part u θ).finish = (c.part θ 1).start ∧ c.part u 1 = (c.part u θ).join (c.part θ 1) := by
  have e : (c.part u θ).finish = (c.part θ 1).start := by rw [N31_6.finish_part, N31_6.start_part]
  have s1 := N4_5B.simple_part hc hu h1 h2.le
  have s2 := N4_5B.simple_part hc (hu.trans h1.le) h2 le_rfl
  have t1 := N15_1.trace_part c hu h1.le h2.le
  have t2 := N15_1.trace_part c (hu.trans h1.le) h2.le le_rfl
  refine ⟨e, N9_4Fin.simple_eq (N4_5B.simple_part hc hu (h1.trans h2) le_rfl) (simple_join e s1 s2 ?_) ?_ ?_ ?_⟩
  · intro p hp hp'
    rw [t1] at hp
    rw [t2] at hp'
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, e'⟩ := hp'
    have hxI : x ∈ unitInterval := ⟨hu.trans hx.1, hx.2.trans h2.le⟩
    have hyI : y ∈ unitInterval := ⟨(hu.trans h1.le).trans hy.1, hy.2⟩
    have h3 := hc hyI hxI e'
    rw [N31_6.start_part]
    congr 1
    exact le_antisymm hx.2 (h3 ▸ hy.1)
  · rw [trace_join e, t1, t2, N15_1.trace_part c hu (h1.trans h2).le le_rfl, ← image_union,
      Icc_union_Icc_eq_Icc h1.le h2.le]
  · rw [start_join e, N31_6.start_part, N31_6.start_part]
  · rw [finish_join e, N31_6.finish_part, N31_6.finish_part]

theorem ne_of_simple (hc : c.Simple) {u v : ℝ} (hu : 0 ≤ u) (h : u < v) (hv : v ≤ 1) :
    (c.part u v).start ≠ (c.part u v).finish := by
  rw [N31_6.start_part, N31_6.finish_part]
  exact fun e => h.ne (hc ⟨hu, h.le.trans hv⟩ ⟨hu.trans h.le, hv⟩ e)

/-- The two parts of a join. -/
theorem parts_of (hs : (a.join b).Simple) (hab : a.finish = b.start) (h1 : a.start ≠ a.finish)
    (h2 : b.start ≠ b.finish) : ∃ θ ∈ Ioo (0 : ℝ) 1, (a.join b).part 0 θ = a ∧ (a.join b).part θ 1 = b ∧
      a.Simple ∧ b.Simple := by
  obtain ⟨θ, h3, h4, h5, h6⟩ := N1_1J.join_parts hab ⟨1, ⟨zero_le_one, le_rfl⟩, h1.symm⟩ h2
  have s1 := N4_5B.simple_part hs le_rfl h3 h4.le
  have s2 := N4_5B.simple_part hs h3.le h4 le_rfl
  rw [h5] at s1
  rw [h6] at s2
  exact ⟨θ, ⟨h3, h4⟩, h5, h6, s1, s2⟩

/-- **The tails of a curve that follows a list.** -/
theorem Trk.tail (hc : c.Simple) (h : Trk (V :: l) c) (hV : IsOpen V) : ∃ G : Set Sph, IsOpen G ∧ c.start ∈ G ∧
    G ⊆ V ∧ ∀ u ∈ Icc (0 : ℝ) 1, c.run u ∈ G → u < 1 ∧ Trk (V :: l) (c.part u 1) := by
  have hsV : c.start ∈ V := by
    rcases h.2 with ⟨-, h2⟩ | ⟨a, b, hab, rfl, -, ha, -⟩
    · exact h2 (start_mem c)
    · rw [start_join hab]; exact ha (start_mem a)
  have hlt : ∀ u ∈ Icc (0 : ℝ) 1, c.run u ≠ c.finish → u < 1 := fun u hu hn =>
    hu.2.lt_of_ne fun e => hn (by rw [e]; rfl)
  rcases h.2 with ⟨rfl, h2⟩ | ⟨a, b, hab, e, h1, ha, hb⟩
  · refine ⟨V ∩ {c.finish}ᶜ, hV.inter isClosed_singleton.isOpen_compl, ⟨hsV, h.1⟩, inter_subset_left,
      fun u hu hG => ?_⟩
    have hu1 := hlt u hu hG.2
    refine ⟨hu1, ne_of_simple hc hu.1 hu1 le_rfl, Or.inl ⟨rfl, ?_⟩⟩
    rw [N15_1.trace_part c hu.1 hu1.le le_rfl]
    rintro _ ⟨v, hv, rfl⟩
    exact h2 ⟨v, ⟨hu.1.trans hv.1, hv.2⟩, rfl⟩
  · obtain ⟨θ, hθ, ea, eb, -, -⟩ := parts_of (e ▸ hc) hab h1 hb.ne
    rw [← e] at ea eb
    have tb : b.trace = c.run '' Icc θ 1 := by rw [← eb, N15_1.trace_part c hθ.1.le hθ.2.le le_rfl]
    have hcl : IsClosed b.trace := Stub.closed b
    refine ⟨V ∩ b.traceᶜ, hV.inter hcl.isOpen_compl, ⟨hsV, ?_⟩, inter_subset_left, fun u hu hG => ?_⟩
    · rw [tb]
      rintro ⟨v, hv, e'⟩
      have := hc ⟨hθ.1.le.trans hv.1, hv.2⟩ ⟨le_rfl, zero_le_one⟩ e'
      linarith [hθ.1, hv.1]
    · have hu' : u < θ := by
        by_contra hcon
        exact hG.2 (by rw [tb]; exact ⟨u, ⟨not_lt.1 hcon, hu.2⟩, rfl⟩)
      obtain ⟨e1, e2⟩ := split_simple hc hu.1 hu' hθ.2
      have hu1 := hu'.trans hθ.2
      refine ⟨hu1, ne_of_simple hc hu.1 hu1 le_rfl, Or.inr ⟨_, _, e1, e2, ne_of_simple hc hu.1 hu' hθ.2.le, ?_, ?_⟩⟩
      · rw [N15_1.trace_part c hu.1 hu'.le hθ.2.le]
        refine Subset.trans ?_ ha
        rw [← ea, N15_1.trace_part c le_rfl hθ.1.le hθ.2.le]
        exact image_mono (Icc_subset_Icc_left hu.1)
      · rw [eb]; exact hb

/-- **Two curves that follow the same list of small sets are close.** -/
theorem Trk.close {ε : ℝ} (hε : 0 ≤ ε) : ∀ {l : List (Set Sph)} {c c' : Curve},
    (∀ V ∈ l, ∀ x ∈ V, ∀ y ∈ V, sdist x y ≤ ε) → Trk l c → Trk l c' → c.fd c' ≤ ε
  | [], _, _, _, h, _ => h.elim
  | V :: l, c, c', hV, h, h' => by
    have base : ∀ {d d' : Curve}, d.trace ⊆ V → d'.trace ⊆ V → d.fd d' ≤ ε := fun {d d'} hd hd' => by
      refine (N17_2Glue.fd_le_sDiam hd hd' ⟨ε, ?_⟩).trans (Real.sSup_le ?_ hε)
      · rintro _ ⟨x, hx, y, hy, rfl⟩; exact hV V (by simp) x hx y hy
      · rintro _ ⟨x, hx, y, hy, rfl⟩; exact hV V (by simp) x hx y hy
    rcases h.2 with ⟨h1, h2⟩ | ⟨a, b, hab, rfl, -, ha, hb⟩ <;>
      rcases h'.2 with ⟨h1', h2'⟩ | ⟨a', b', hab', rfl, -, ha', hb'⟩
    · exact base h2 h2'
    · rw [h1] at hb'; exact hb'.elim
    · rw [h1'] at hb; exact hb.elim
    · have h3 := CurveMeas.dist_join_le hab hab'
      rw [CurveBorel.dist_eq_fd, CurveBorel.dist_eq_fd, CurveBorel.dist_eq_fd] at h3
      exact h3.trans (max_le (base ha ha') (hb.close hε (fun W hW => hV W (by simp [hW])) hb'))

/-! ### The restart -/

/-- **Positivity through the restart.** -/
theorem restart_pos {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (hσ : ∀ s j, avoid k ≤ σ s j) {K : Set Sph}
    (hK : Met K) {G E : Set Curve} (hG : chordal k (S.word σ) {X | X.through K ∈ G} ≠ 0)
    (h : ∀ b ∈ G, Stub b → ∃ (h : SphereMap) (r : Side → ℝ → ℝ) (hs : Slit b h r),
      chordal k (cutD σ hs) {C | zz b h C ∈ E} ≠ 0) : chordal k (S.word σ) E ≠ 0 := by
  intro hE
  set μ := chordal k (S.word σ) with hμ
  obtain ⟨κ, hκ⟩ := restart_int hk hσ hK
  set E' := toMeasurable μ E with hE'
  have hE0 : μ E' = 0 := by rw [measure_toMeasurable]; exact hE
  have hEm : MeasurableSet E' := measurableSet_toMeasurable _ _
  obtain ⟨h1, h2, h3⟩ := hκ (E'.indicator 1) (measurable_one.indicator hEm).aemeasurable
  rw [lintegral_indicator_one hEm, hE0, lintegral_eq_zero_iff' h2] at h3
  refine hG (measure_mono_null (t := {X | ¬ (Middle X → X.through K ∉ G)} ∪ {X | ¬ Middle X}) ?_ ?_)
  · intro X hX
    by_cases hm : Middle X
    · exact Or.inl fun hc => hc hm hX
    · exact Or.inr hm
  · refine measure_union_null ?_ (ae_iff.1 (ae_mid hk hσ))
    refine ae_iff.1 ?_
    filter_upwards [h1, h3] with X h4 h5 hm hXG
    obtain ⟨g, r, hs, hne⟩ := h _ hXG (first_stub hK hm).2.2.2.2
    obtain ⟨h6, h7⟩ := h4 g r hs
    have h8 : ∫⁻ C, E'.indicator 1 (zz (X.through K) g C) ∂chordal k (cutD σ hs) = 0 := by rw [← h7]; exact h5
    rw [lintegral_eq_zero_iff' h6] at h8
    refine hne (measure_mono_null (fun C hC => ?_) (ae_iff.1 h8))
    show ¬ (E'.indicator 1 (zz (X.through K) g C) : ℝ≥0∞) = 0
    rw [indicator_of_mem (show zz (X.through K) g C ∈ E' from subset_toMeasurable μ E hC)]
    simp

end IGBlueprint.Lib.N13_2Fin
