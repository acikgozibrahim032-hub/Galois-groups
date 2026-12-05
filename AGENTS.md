# Agent Kuralları (AGENTS.md)

Bu depoda çalışan tüm yapay zeka ajanları aşağıdaki teknik ve Git iş akışı kurallarına uymalıdır.

## 1. Git İş Akışı (Pull, Commit, Push)
- **Başlamadan önce çek (Pull):** Herhangi bir dosya düzenlemeden önce mutlaka `git pull --rebase origin main` çalıştırarak yerel depoyu güncelle.
- **Küçük ve anlamlı commit at:** Her tamamlanan ispat adımı, betik veya dokümantasyon güncellemesi için açıklayıcı commit mesajları kullan (`proof:`, `feat:`, `exp:`, `docs:`, `fix:` ön ekleriyle).
- **Doğruladıktan sonra gönder (Push):** Değişiklikler derlenip test edildikten sonra `git push origin main` (veya ilgili özellik dalına) ile uzak depoya gönder.
- **Güvenlik:** Asla `git push --force` kullanma ve kırık derleme (broken build) içeren kodları `main` dalına gönderme.

## 2. Lean 4 ve Mathlib4 Kuralları
- Yeni bir lemma yazmadan önce `mathlib4` içinde mevcut karşılığını ara.
- Final commitlerde `sorry` bırakma; geçici iskeletlerde `sorry` kullanıldıysa açıklama satırıyla gerekçesini belirt.
- Her Lean değişikliğinden sonra `lake build` çalıştırarak hatasız derlendiğini doğrula.

## 3. SageMath ve Deney Kuralları
- Tüm hesaplama betiklerini tekrarlanabilir (deterministic) ve parametrik yaz.
- Deney çıktılarını ve gözlemlenen örüntüleri tarih ve parametre aralığıyla birlikte `notes/` altına kaydet.
