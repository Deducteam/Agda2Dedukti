require open AgdaTheory.noEta.Base;
require open AgdaTheory.Levels;

symbol Set : El (set_ (s (sₙ (sₙ 0ₙ)) z)) (⋄ (set_ (s (sₙ 0ₙ) z)));

symbol Prop : El (set_ (s (sₙ (sₙ 0ₙ)) z)) (⋄ (set_ (s (sₙ 0ₙ) z)));


constant symbol Level : El (set_ (s (sₙ 0ₙ) z)) (⋄ (set_ (s 0ₙ z)));
rule El _ Level ↪ L;

symbol lzero : El (set_ (s 0ₙ z)) Level;
rule lzero ↪ s 0ₙ z;

symbol lsuc : El (set_ (s 0ₙ z)) (⇝ (set_ (s 0ₙ z)) (set_ (s 0ₙ z)) Level (λ {|!ℓ|}, Level));
rule lsuc ↪ s (sₙ 0ₙ);

symbol {|!_⊔_|} : El (set_ (s 0ₙ z)) (⇝ (set_ (s 0ₙ z)) (set_ (s 0ₙ z)) Level (λ {|!ℓ₁|}, (⇝ (set_ (s 0ₙ z)) (set_ (s 0ₙ z)) Level (λ {|!ℓ₂|}, Level))));
rule {|!_⊔_|} ↪ λ x y, x ⊕ y;

