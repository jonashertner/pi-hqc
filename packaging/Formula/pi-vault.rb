class PiVault < Formula
  desc "Triple-hybrid post-quantum file sealer (X25519 + ML-KEM-1024 + pi-HQC-256 + AES-256-GCM)"
  homepage "https://brave.new"
  url "https://github.com/brave-new-crypto/pi-hqc/archive/refs/tags/v1.0.0.tar.gz"
  sha256 "REPLACE_WITH_RELEASE_TARBALL_SHA256"
  license any_of: ["Apache-2.0", "MIT"]
  head "https://github.com/brave-new-crypto/pi-hqc.git", branch: "main"

  # Requires OpenSSL >= 3.5 (for NIST FIPS 203 ML-KEM-1024 EVP support)
  depends_on "openssl@3"

  def install
    ossl = Formula["openssl@3"]
    cd "c" do
      system "make", "all",
             "CC=#{ENV.cc}",
             "ARCH_FLAGS=",
             "OSSL_CFLAGS=-I#{ossl.opt_include}",
             "OSSL_LIBS=-L#{ossl.opt_lib} -lcrypto"
      bin.install "pi-vault"
      lib.install "libpihqc.a"
      include.install "include/pihqc.h"
    end
    doc.install "README.md", "PATENTS.md", "SECURITY.md", "GOVERNANCE.md"
  end

  test do
    system bin/"pi-vault", "keygen", "-o", testpath/"alice"
    assert_predicate testpath/"alice.pub", :exist?
    assert_predicate testpath/"alice.sec", :exist?
    assert_equal 14_007, (testpath/"alice.pub").size
    assert_equal 17_271, (testpath/"alice.sec").size

    plaintext = testpath/"secret.txt"
    plaintext.write "brave.new verified post-quantum triple-hybrid test payload\n"

    sealed = testpath/"secret.txt.pivault"
    restored = testpath/"restored.txt"

    system bin/"pi-vault", "encrypt", "-r", testpath/"alice.pub", "-i", plaintext, "-o", sealed
    assert_predicate sealed, :exist?

    inspect_out = shell_output("#{bin}/pi-vault inspect -i #{sealed}")
    assert_match "PIVAULT1", inspect_out
    assert_match "pi-HQC-256", inspect_out
    assert_match "ML-KEM-1024", inspect_out

    system bin/"pi-vault", "decrypt", "-k", testpath/"alice.sec", "-i", sealed, "-o", restored
    assert_equal plaintext.read, restored.read
  end
end
